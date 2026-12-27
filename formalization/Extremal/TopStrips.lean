import Extremal.TopGauge
noncomputable section
namespace Extremal
open Set Topology Filter Geo P3A P2B
open scoped Manifold ContDiff
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 2600
variable {Y : Type} [TopologicalSpace Y] [MulAction T Y]
  {m : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}
variable {E' A : Type} [TopologicalSpace A] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [ChartedSpace A Y]
  {I : ModelWithCorners ℝ E' A} {y : Y} {n k : Z 3}


open Geo.Singular

def strip (m : Y → P6.Dual) (W : Finset (Z 3)) (n : Z 3) : Set Y :=
  {x | ∀ j ∈ W.erase n, m x (ivec n) < m x (ivec j)}

def strips (m : Y → P6.Dual) (W : Finset (Z 3)) : Set Y := ⋃ i : W, strip m W i

theorem open_strip (p : Stratified m b W) (i : W) : IsOpen (strip m W i) := by
  have e : strip m W i =
      ⋂ j ∈ W.erase (↑i), {v : P6.Dual | v (ivec i) < v (ivec j)}.preimage m := by
    ext; simp [strip]
  rw [e]
  exact isOpen_biInter_finset fun _ _ =>
    (isOpen_lt (by fun_prop) (by fun_prop)).preimage p.link.continuous

omit [TopologicalSpace Y] [MulAction T Y] in
theorem strip_disjoint (i j : W) (hx : y ∈ strip m W i) (hy : y ∈ strip m W j) : i = j := by
  by_contra ne
  have e : i.val ≠ j.val := mt Subtype.ext ne
  exact lt_asymm (hx j (Finset.mem_erase.mpr ⟨e.symm,j.property⟩))
    (hy i (Finset.mem_erase.mpr ⟨e,i.property⟩))

theorem strip_inv (p : Stratified m b W) (g : T) (hx : y ∈ strip m W n) :
    g • y ∈ strip m W n := by
  intro j hj
  rw [(orb p).stable g y]
  exact hx _ hj

theorem strip_center (p : Stratified m b W) (h : actives W (m y) = {n}) :
    y ∈ strip m W n := by
  intro j hj
  obtain ⟨e,hj⟩ := Finset.mem_erase.mp hj
  rw [(mem_actives.mp (show n ∈ actives W (m y) from h.symm ▸ Finset.mem_singleton_self n)).2]
  apply lt_of_le_of_ne (((p.labels _).mp hj).2 _ (mem_range_self _))
  intro hz
  exact e (Finset.mem_singleton.mp (h ▸ mem_actives.mpr ⟨hj,hz.symm⟩))

theorem strip_cover (p : Stratified m b W) :
    freeLink m W ∪ strips m W = {y | m y ∉ (range m).extremePoints ℝ} := by
  ext y
  change _ ↔ m y ∉ (range m).extremePoints ℝ
  rw [p.vertices (mem_range_self y),mem_union,free_iff p]
  constructor
  · rintro (h|h) hc
    · simp [h] at hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨j,k,ne,he⟩ := Finset.card_eq_two.mp hc
    have eq (l) (hl : l ∈ actives W (m y)) : l = i.val := by
      obtain ⟨hw,hz⟩ := mem_actives.mp hl
      by_contra hn
      exact (hi l (Finset.mem_erase.mpr ⟨hn,hw⟩)).not_ge
        (hz ▸ ((p.labels _).mp i.property).2 _ (mem_range_self y))
    exact ne ((eq _ (by simp [he] : j ∈ actives W (m y))).trans
      (eq _ (by simp [he] : k ∈ actives W (m y))).symm)
  · intro h
    by_cases e : (actives W (m y)).card = 0
    · exact Or.inl (Finset.card_eq_zero.mp e)
    have le := p.card (mem_range_self y)
    obtain ⟨n,en⟩ := Finset.card_eq_one.mp (show (actives W (m y)).card = 1 by omega)
    have hn := (mem_actives.mp (show n ∈ actives W (m y) by simp [en])).1
    exact Or.inr (mem_iUnion.mpr ⟨⟨n,hn⟩,strip_center p en⟩)

variable [T2Space Y] [ContinuousSMul T Y]

theorem free_paths (p : Stratified m b W) (charts : ∀ y, patch m W y) :
    PathConnectedSpace (freeLink m W) := by
  obtain ⟨⟨s,hs,es⟩,_⟩ := trivialize p charts
  obtain ⟨z,hz,_,hi⟩ := p.full
  have iz : z ∈ strict W := p.interiorCone ▸ hi
  let _ : PathConnectedSpace (freeBase m W) := isPathConnected_iff_pathConnectedSpace.mp
    ((p.link.convex.inter (strict_convex W)).isPathConnected ⟨z,hz,iz⟩)
  let f : T × ↥(freeBase m W) → ↥(freeLink m W) := fun a => ⟨a.1 • s a.2,by
    change m (a.1 • s a.2) ∈ strict W
    rw [(orb p).stable,es]
    exact a.2.property.2⟩
  have surj : Function.Surjective f := by
    rintro ⟨y,hy⟩
    let a : freeBase m W := ⟨m y,mem_range_self y,hy⟩
    obtain ⟨g,hg⟩ := p.link.orbit_iff.mp (show m y = m (s a) from (es a).symm)
    exact ⟨(g,a),Subtype.ext hg⟩
  exact surj.pathConnectedSpace ((continuous_fst.smul (hs.comp continuous_snd)).subtype_mk _)

structure Meridian (m : Y → P6.Dual) (W : Finset (Z 3)) (n : Z 3) where
  r : C(unitInterval,Y)
  inside : ∀ t, r t ∈ strip m W n
  free : r 1 ∈ freeLink m W
  w : C(Circle,T)
  u : C(T,Circle)
  left : ∀ t, u (w t) = t
  fixed : ∀ t, w t • r 0 = r 0

omit [T2Space Y] [ContinuousSMul T Y] in
theorem side_move (p : Stratified m b W) (s : Side I m W y n) :
    ∃ r : C(unitInterval,Y), (∀ t, r t ∈ strip m W n) ∧
      r 0 = y ∧ r 1 ∈ s.f.target ∧ r 1 ∈ freeLink m W := by
  have zy := (s.overlap p s.center).1.mp ((s.overlap p s.center).2.1.mpr s.atCenter)
  let f := fun t : ℝ => ((s.f.symm y).1,(s.f.symm y).2.1,(t : ℂ))
  have e : f 0 = s.f.symm y := Prod.ext rfl (Prod.ext rfl (Complex.ofReal_zero.trans zy.symm))
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : f 0 ∈ s.f.source := e.symm ▸ s.f.map_target s.center
  have h1 : s.f (f 0) = y := by rw [e]; exact s.f.right_inv s.center
  have co := s.f.toOpenPartialHomeomorph.continuousOn
  have cm : ContinuousAt (fun t => s.f (f t)) 0 :=
    (co.continuousAt (s.f.open_source.mem_nhds h0)).comp hf.continuousAt
  have hs : s.f (f 0) ∈ strip m W n := h1.symm ▸ strip_center p s.atCenter
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ s.f.source ∧ s.f (f t) ∈ strip m W n :=
    Filter.Eventually.and (hf.continuousAt (s.f.open_source.mem_nhds h0))
      (cm ((open_strip p ⟨n,s.label⟩).mem_nhds hs))
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp ht
  let q (t : unitInterval) := ε/2 * t.val
  have good (t) : f (q t) ∈ s.f.source ∧ s.f (f (q t)) ∈ strip m W n := by
    apply he
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ q t by
      exact mul_nonneg (by positivity) t.property.1)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) t.property.2) (by linarith)
  have cq : Continuous q := by unfold q; fun_prop
  let r : C(unitInterval,Y) := ⟨_,co.comp_continuous (hf.comp cq) (fun t => (good t).1)⟩
  refine ⟨r,fun t => (good t).2,?_,s.f.map_source (good 1).1,?_⟩
  · change s.f (f (q 0)) = y
    simpa [q] using h1
  · apply (free_iff p).mpr
    apply (s.overlap p (x := r 1) (s.f.map_source (good 1).1)).2.2.2.1.mp
    rw [show s.f.symm (r 1) = f (q 1) from s.f.left_inv (good 1).1]
    simp [f,q,hε.ne']


omit [T2Space Y] in
theorem side_meridian (p : Stratified m b W) (s : Side I m W y n) :
    Nonempty (Meridian m W n) := by
  obtain ⟨r,hr,e,h1,free⟩ := side_move p s
  let z := (s.f.symm (r 1)).2.2
  have hz : z ≠ 0 := (s.overlap p h1).2.2.2.1.mpr ((free_iff p).mp free)
  have c : Continuous (fun g : T => s.f.symm (g • r 1)) :=
    s.f.symm.toOpenPartialHomeomorph.continuousOn.comp_continuous
      (continuous_id.smul continuous_const) (fun g => s.stable g h1)
  have c1 : Continuous (fun g : T => (s.split g).1) := by
    convert c.fst.mul (continuous_const (y := (s.f.symm (r 1)).1⁻¹)) using 1
    funext g
    change (s.split g).1 = (s.f.symm (g • r 1)).1 * (s.f.symm (r 1)).1⁻¹
    rw [s.inverse _ _ h1]
    exact (mul_inv_cancel_right _ _).symm
  have c2 : Continuous (fun g : T => (s.split g).2) := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    convert c.snd.snd.div_const z using 1
    funext g
    change ((s.split g).2 : ℂ) = (s.f.symm (g • r 1)).2.2 / z
    rw [s.inverse _ _ h1]
    exact (mul_div_cancel_right₀ (↑(s.split g).2 : ℂ) hz).symm
  let h := Continuous.homeoOfEquivCompactToT2 (f := s.split.toEquiv) (c1.prodMk c2)
  refine ⟨⟨r,hr,free,⟨fun u => h.symm (1,u),by fun_prop⟩,⟨_,c2⟩,?_,?_⟩⟩
  · intro t
    exact congrArg Prod.snd (h.apply_symm_apply (1,t))
  · intro t
    rw [e]
    let g := s.split.symm (1,t)
    have zy := (s.overlap p s.center).1.mp ((s.overlap p s.center).2.1.mpr s.atCenter)
    have eq : s.f.symm (g • y) = s.f.symm y := by
      rw [s.inverse g _ s.center,show s.split g = (1,t) from s.split.apply_symm_apply _]
      exact Prod.ext (one_mul _) (Prod.ext rfl (by rw [zy,mul_zero]))
    exact (s.f.right_inv (s.stable g s.center)).symm.trans
      ((congrArg (fun z => s.f z) eq).trans (s.f.right_inv s.center))

end Extremal
#print axioms Extremal.side_meridian
