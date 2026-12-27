import Results.GPathSolved
import Results.CompactCriterion
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter Input Label
open PentagonToric (Vec)
open scoped Topology ContDiff
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 440000

namespace JunctionScale
variable {K : Set Plane}

theorem dual_value (U : Barrier K) (T : Target K) :
    EqOn (Input.dual U.ψ) U.u K := by
  have h (x : Plane) (hx : x ∈ interior K) : Input.dual U.ψ x = U.u x := by
    have hv := U.primal.value T (U.g x)
    rw [U.left _ hx,Barrier.ψ,U.left _ hx] at hv
    linarith
  intro y hy
  have hy' : y ∈ closure (interior K) := by
    rw [T.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,T.inside⟩]
    exact subset_closure hy
  have : (𝓝[interior K] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy'
  have ha := (dual_continuous T.extend U.primal.growth y hy).mono interior_subset
  have hb := (U.cont y hy).mono interior_subset
  apply tendsto_nhds_unique ha
  exact hb.congr' ((show ∀ᶠ x in 𝓝[interior K] y, x ∈ interior K from self_mem_nhdsWithin).mono
    (fun x hx => (h x hx).symm))

variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)

theorem identifies (U : Barrier (body v z)) (D : Label.Data v F z) (c : ℝ)
    (hu : ∀ y ∈ body v z, entropy v z y + D.h y = 3 * U.u y + c)
    (hg : ∀ y ∈ body v z, G v F z D.k y = (3:ℝ) • U.g y) :
    let S := D.primal hz hv height
    (∀ x, S.q x = U.q ((1/3:ℝ) • x)) ∧ (∀ x, S.ψ x = 3 * U.ψ ((1/3:ℝ) • x) - c) := by
  intro S
  let V := D.asDual hz hv height
  have h (x : Plane) : V.q x = U.q ((1/3:ℝ) • x) := by
    apply V.inj (V.mem x) (U.mem _)
    rw [V.right]
    change x = G v F z D.k _
    rw [hg _ (interior_subset (U.mem _)),U.right,smul_smul]
    norm_num
  refine ⟨h,?_⟩
  intro x
  change V.ψ x = _
  rw [Dual.ψ,h,Barrier.ψ]
  change dot _ _ - (entropy _ _ _ + D.h _) = _
  rw [hu _ (interior_subset (U.mem _))]
  simp [dot]
  ring

#print axioms identifies
#print axioms dual_value
end JunctionScale
end PolarVolumes.LocalLift
