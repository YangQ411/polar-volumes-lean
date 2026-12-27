import Results.RealizeDescent
import Results.RealizeSmooth
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input
open PentagonToric (Vec)
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 800000
open Linearization.Model

variable {K : Set Plane} {f : Plane → ℝ} {D : Plane → Differential}

lemma contract_data (T : Target K) (hf : ContinuousOn f K) (hd : ContinuousOn D K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, (∀ x ∈ K, t • x ∈ interior K) ∧
      ∀ x ∈ K, dist (f (t • x)) (f x) ≤ ε ∧ dist (t • D (t • x)) (D x) ≤ ε := by
  let S := (Icc (0:ℝ) 1) ×ˢ K
  let a : ℝ × Plane → Plane := fun p => (1-p.1) • p.2
  have hc : Continuous a := by unfold a; fun_prop
  have hi (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (x : Plane) (hx : x ∈ K) :
      (1-t) • x ∈ interior K := by
    have h := T.convex.add_smul_sub_mem_interior hx T.inside ht
    rw [sub_smul,one_smul]
    simpa [sub_eq_add_neg] using h
  have hm : MapsTo a S K := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    rcases ht.1.eq_or_lt with h | h
    · change 0 = t at h
      subst t
      simpa [a]
    exact interior_subset (hi t ⟨h,ht.2⟩ x hx)
  let g : ℝ × Plane → ℝ × Differential := fun p => (f (a p),(1-p.1) • D (a p))
  have hg : ContinuousOn g S :=
    (hf.comp hc.continuousOn hm).prodMk
      ((continuous_const.sub continuous_fst).continuousOn.smul (hd.comp hc.continuousOn hm))
  have hs : IsCompact S := isCompact_Icc.prod T.compact
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hg) ε he
  let t := min (δ/2) 1
  have ht : 0 < t := lt_min (half_pos hδ) zero_lt_one
  have ht' : t ≤ 1 := min_le_right _ _
  refine ⟨1-t,hi t ⟨ht,ht'⟩,?_⟩
  intro x hx
  have hdis : dist (t,x) ((0:ℝ),x) < δ := by
    rw [Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht,max_eq_left ht.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hh := h (t,x) ⟨⟨ht.le,ht'⟩,hx⟩ (0,x) ⟨⟨le_rfl,zero_le_one⟩,hx⟩ hdis
  simpa [g,a,Prod.dist_eq] using hh.le

def UniformFirst (K : Set Plane) (f : Plane → ℝ) (D : Plane → Differential) :=
  ∀ ε : ℝ, 0 < ε → ∃ g : tests, ∀ x ∈ K,
    dist (g.val x) (f x) ≤ ε ∧ dist (fderiv ℝ g.val x) (D x) ≤ ε

theorem approximate_first (T : Target K) (hf : ContinuousOn f K) (hd : ContinuousOn D K)
    (h : ∀ x ∈ interior K, HasFDerivAt f (D x) x)
    (hs : ∀ x ∈ interior K, ContDiffAt ℝ 2 f x) : UniformFirst K f D := by
  intro ε he
  obtain ⟨t,ht,hb⟩ := contract_data T hf hd (half_pos he)
  let L : Plane →L[ℝ] Plane := t • ContinuousLinearMap.id ℝ Plane
  have hdiff (x : Plane) (hx : x ∈ L ⁻¹' interior K) :
      ContDiffAt ℝ 1 (f ∘ L) x := ((hs _ hx).of_le (by norm_num)).comp x L.contDiff.contDiffAt
  obtain ⟨g,hg,hg',heq⟩ := cutoff_c1 T.compact (isOpen_interior.preimage L.continuous)
    (fun x hx => ht x hx) hdiff
  obtain ⟨a,ha,ha'⟩ := compact_smoothing T.compact hg' hg (half_pos he)
  refine ⟨⟨a,ha⟩,?_⟩
  intro x hx
  have hg0 : g x = f (t • x) := (heq x hx).eq_of_nhds
  have hg1 : fderiv ℝ g x = t • D (t • x) := by
    rw [(heq x hx).fderiv_eq,((h (L x) (ht x hx)).comp x L.hasFDerivAt).fderiv]
    ext v
    simp [L]
  have hh := ha' x hx
  rw [hg0,hg1] at hh
  exact ⟨(dist_triangle _ _ _).trans ((add_le_add hh.1 (hb x hx).1).trans_eq (add_halves ε)),
    (dist_triangle _ _ _).trans ((add_le_add hh.2 (hb x hx).2).trans_eq (add_halves ε))⟩

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover J Z4 Plane} {α : ℝ} {s : Set Plane}
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
include hv in
theorem Genuine.smooth_tests (H : Genuine v z A) (T : Target (body v z))
    (u : A.TwoSpace α) (ha : 0 < α) :
    UniformFirst (body v z) (jetValue u) (interiorD (body v z) (jetValue u)) := by
  obtain ⟨hd,h⟩ := H.derivative_extension hv T u ha
  exact approximate_first T (H.descent ha (A.inclusion α u)) hd h
    (fun _ hx => H.interior_c2 hv u ha hx)

#print axioms Genuine.smooth_tests
end PolarVolumes.LocalLift