import Strengthening.RankBase
import Toric.Reeb
import Geo.Singular

/-! Recover the effective moment cone of the very same link from its stabilizers. -/
noncomputable section
namespace Strengthening
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set Geo Geo.Forward Geo.Transport P2B P3A Extremal
open PolarVolumes.GeneralRank
open PolarVolumes.Reduction.Patch (Coord)
open RoundTwo.Gen (Index)
open scoped Matrix Real
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 900000
set_option maxRecDepth 3500

variable {b : E 3} {k : ℕ}

/-- The rational linear form of height three on a full-rank direction with
third entry three is forced to be the original last-coordinate projection. -/
theorem height_projection {L : P6.Dual} (a : SliceFrame L)
    (hr : rankQ b = 3) (hb : b 2 = 3) (hh : L b = 3) (x : E 3) : L x = x 2 := by
  let q : Fin 3 → ℚ := fun i => a.Q⁻¹ i 2
  let e : Fin 3 → ℚ := fun i => if i = 2 then 1 else 0
  have form (u : E 3) : (∑ i, q i • u i) = L u := by
    rw [← a.charge,SliceFrame.comp,a.invQ]
    change _ = ∑ i, u i * algebraMap ℚ ℝ (q i)
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def,mul_comm]
  have pr (u : E 3) : (∑ i, e i • u i) = u 2 := by
    simp [e]
  have h : ∑ i, (q i - e i) • b i = 0 := by
    simp only [sub_smul,Finset.sum_sub_distrib,form,pr,hh,hb,sub_self]
  have eq : q = e := funext fun i => sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp (full_independent hr) _ h i)
  rw [← form x,eq,pr]

/-- Inclusion of these circles suffices. Their common last speed one
recovers the time modulo the period, so all three speeds agree. -/
theorem wind_height_one {n m : Z 3} (hn : n 2 = 1) (hm : m 2 = 1)
    (sub : ∀ t, ∃ u, wind m u = wind n t) : n = m := by
  funext i
  suffices (n i : ℝ) = (m i : ℝ) by exact_mod_cast this
  apply eq_speed
  intro t
  obtain ⟨u,hu⟩ := sub t
  have et : Circle.exp u = Circle.exp t := by
    simpa [wind,hn,hm] using congrFun hu 2
  have ei : Circle.exp (u * (m i : ℝ)) = Circle.exp (t * (n i : ℝ)) := congrFun hu i
  rw [← ei,mul_comm u,mul_comm t,Circle.exp_intCast_mul,Circle.exp_intCast_mul,et]

theorem wind_label {Y : Type} [TopologicalSpace Y] [MulAction T Y]
    {f : Y → P6.Dual} {W : Finset (Z 3)} (p : Stratified f b W)
    (hw : ∀ n ∈ W, n 2 = 1) (m : Z 3) (hm : m 2 = 1)
    (x : Y) (hs : ∀ g : T, g • x = x ↔ ∃ u : ℝ, wind m u = g) : m ∈ W := by
  have ne : (actives W (f x)).Nonempty := by
    by_contra h
    have he := (p.groups x).free.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    have hg : wind m π ∈ MulAction.stabilizer T x := (hs _).mpr ⟨π,rfl⟩
    rw [he,Subgroup.mem_bot] at hg
    exact Circle.exp_pi_ne_one (by simpa [wind,hm] using congrFun hg 2)
  obtain ⟨n,hn⟩ := ne
  obtain ⟨hnw,h0⟩ := mem_actives.mp hn
  have eq := wind_height_one (hw n hnw) hm
    (fun t => (hs _).mp (Geo.Singular.wind_fixed p hnw x h0 t))
  exact eq ▸ hnw

theorem ray_inj {s : Sharp.Param k ℤ} (hs : Sharp.Strict (Sharp.point s)) :
    Function.Injective (fun i => toLattice (Fwd.ray s i)) := by
  intro i j hij
  apply Sharp.distinct hs
  apply congrArg Sharp.castV
  exact Prod.ext (congrFun hij 0) (congrFun hij 1)

/-- Stabilizers of the k+3 distinct rays exhaust the intrinsic labels.
No identification of an auxiliary lattice or extra diagram hypothesis
is required on the universal competitor class. -/
theorem ray_cone {M J : Type} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace Coord M] {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
    {ν : Measure M} {a : C(Reduction.T,C(M,M))}
    {ξ : J → Domain → Domain} {η : J → P2Q.Form}
    (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)
    (hf : ∀ i p, p ∈ Fwd.Warp.region (Vol.chart D i).target → Fwd.Warp.RicciFlat (d.conn i) p)
    (s : Sharp.Param k ℤ) (hs : Sharp.Strict (Sharp.point s))
    (hr : rankQ b = 3) (hb : b 2 = 3)
    (hst : ∀ i, ∃ y : M, ∀ t : P2B.T, a (radiansEquiv.symm t) y = y ↔
      ∃ u : ℝ, P2B.wind (toLattice (Fwd.ray s i)) u = t) :
    insert 0 (range (h.μ d)) = characterCone (Fwd.ray s) := by
  let _ := h.action
  let _ := h.coneAction
  obtain ⟨W,H⟩ := (linkReduction h d).1
  obtain ⟨L,hl,ht,_⟩ := Extremal.height h d hf H
  obtain ⟨A⟩ := make_frame H.out.link.toPolyhedral ht
  have hw (n) (hn : n ∈ W) : n 2 = 1 := by
    have ht1 := ht n hn
    rw [height_projection A hr hb hl] at ht1
    change (n 2 : ℝ) = 1 at ht1
    exact_mod_cast ht1
  let f := fun i : Index k => toLattice (Fwd.ray s i)
  have mem (i) : f i ∈ W := by
    obtain ⟨x,hx⟩ := hst i
    exact wind_label H.out.link hw (f i) rfl x hx
  have eq : Finset.univ.image f = W := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro n hn
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
      exact mem i
    · rw [Finset.card_image_of_injective _ (ray_inj hs),Finset.card_univ,Fintype.card_fin]
      exact Extremal.topology h d H
  rw [H.out.image]
  ext w
  change (∀ n ∈ W, 0 ≤ w (ivec n)) ↔ ∀ i, 0 ≤ w (ivec (f i))
  constructor
  · exact fun hw i => hw _ (mem i)
  · intro hh n hn
    rw [← eq] at hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
    exact hh i

end Strengthening
