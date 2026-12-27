import Results.EGeoRefMove
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace FluxJet
open RadialJet


variable {K : Set Plane}

def admitsStep (V : Barrier K) (p : Plane × Plane) :=
  ∃ T : Plane × Plane → Plane, ContDiffAt ℝ ∞ T p ∧
    ∀ᶠ z in 𝓝 p, z.1 ∈ interior K → T z = V.q (V.g z.1 + z.2)

theorem dense_inside (V : Barrier K) {q : Plane} (hq : q ∈ K) :
    (𝓝[interior K] q).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [V.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,V.inside⟩]
  exact subset_closure hq

theorem shift_finite (V : Barrier K)
    (hs : ∀ q ∈ K, ∀ᶠ p in 𝓝 (q,(0:Plane)), admitsStep V p)
    (k : Plane → Plane) {q : Plane} (hq : q ∈ K) (dk : ContDiffAt ℝ ∞ k q) :
    ∃ T : Plane → Plane, ContDiffAt ℝ ∞ T q ∧
      ∀ᶠ y in 𝓝 q, y ∈ interior K → T y = V.q (V.g y + k y) := by
  let G := {p | admitsStep V p}
  have hK : K ×ˢ {(0:Plane)} ⊆ interior G := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = 0 at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (hs x hx)
  obtain ⟨U,W,_,hw,hu,hw₀,hG⟩ := generalized_tube_lemma V.compact
    isCompact_singleton isOpen_interior hK
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • k q) atTop (𝓝 (0:Plane)) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).smul
      (tendsto_const_nhds (x:=k q) (f:=(atTop : Filter ℕ)))
  obtain ⟨N,hN,hW⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (hw.eventually_mem (hw₀ (mem_singleton _))))).exists
  let step (x : Plane) := (N:ℝ)⁻¹ • k x
  have hi (n : ℕ) : ∃ T : Plane → Plane, ContDiffAt ℝ ∞ T q ∧
      ∀ᶠ y in 𝓝 q, y ∈ interior K → T y = V.q (V.g y + (n:ℝ) • step y) := by
    induction n with
    | zero =>
      exact ⟨id,contDiffAt_id,Eventually.of_forall fun y hy => by simp [V.left y hy]⟩
    | succ n ih =>
      obtain ⟨T,hT,eT⟩ := ih
      have := dense_inside V hq
      have hm : T q ∈ K := by
        apply V.compact.isClosed.mem_of_tendsto
          (hT.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=interior K)))
        filter_upwards [eT.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y he hy
        rw [he hy]
        exact interior_subset (V.mem _)
      obtain ⟨S,hS,eS⟩ := show admitsStep V (T q,step q) from interior_subset (hG ⟨hu hm,hW⟩)
      have hd : ContDiffAt ℝ ∞ (fun y => (T y,step y)) q :=
        hT.prodMk ((contDiffAt_const (c:=(N:ℝ)⁻¹)).smul dk)
      refine ⟨_,hS.comp q hd,?_⟩
      filter_upwards [eT,hd.continuousAt.eventually eS] with y hy hz
      intro h
      have hv : T y ∈ interior K := by rw [hy h]; exact V.mem _
      change S (T y,step y) = _
      rw [hz hv]
      simp only [hy h,V.right,Nat.cast_succ,add_smul,one_smul,add_assoc]
  obtain ⟨T,hT,eT⟩ := hi N
  refine ⟨T,hT,?_⟩
  filter_upwards [eT] with y hy
  intro h
  rw [hy h]
  simp [step,smul_smul,mul_inv_cancel₀ (show (N:ℝ) ≠ 0 by positivity)]

#print axioms shift_finite
end FluxJet
end PolarVolumes.LocalLift
