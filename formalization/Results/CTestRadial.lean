import Results.EllipticDivergence

noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}

set_option maxHeartbeats 1400000 in
theorem radial_divergence (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (hk : IsCompact (body v z))
    (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (S : Plane → Mat)
    {s : Set Plane} (hs : IsOpen s) (hK : s ∩ sector T q₀ ⊆ body v z) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height hk
    (∀ q ∈ s ∩ sector T q₀, q ∈ interior (body v z) →
      dualMatrix U.g q = (linearPart T)ᵀ *
        ((Matrix.diagonal (corner T q₀ q))⁻¹ + S (corner T q₀ q)) * linearPart T) →
    ∀ u : tests, ∃ f : Plane → ℝ,
      divergence (inverseBlock S) (u.val ∘ liftPoint T q₀) =ᵐ[volume.restrict (domain T q₀ s)]
        f ∘ liftPoint T q₀ := by
  intro U hN u
  refine ⟨planarDiv (pathFlux (invM v F z k) u),?_⟩
  have ha : Reg (body v z) (invM v F z k) := fun a ha => (inv_smooth v F z k (dk a ha) (hd a ha)).2
  have hi := Oscillation.ae_inside U.convex
  have hc := (lift_smooth T q₀).continuous
  filter_upwards [pull_ae T q₀ hs hK hi,
    ae_restrict_mem (domain_open T q₀ hs).measurableSet,ae_restrict_of_ae diag_y_ne_ae]
    with w hwi hws hw
  apply flux_div T q₀ S u _ w hw (pathFlux_diff ha u _ (interior_subset hwi))
  filter_upwards [(domain_open T q₀ hs).eventually_mem hws,
    (isOpen_interior.preimage hc).eventually_mem hwi] with a hsa hia
  change liftPoint T q₀ a ∈ interior (body v z) at hia
  have hsct : liftPoint T q₀ a ∈ sector T q₀ := by
    change corner T q₀ (liftPoint T q₀ a) ∈ quadrant
    rw [corner_lift]
    exact y_quadrant a
  have hh := hN _ ⟨hsa,hsct⟩ hia
  rw [corner_lift] at hh
  refine ⟨(coordPos T (dual_pos U _ hia) hh).det_pos.ne',?_⟩
  rw [← hh,label_inverse v F z hv k hd _ hia]
  change _ = (entries (fderiv ℝ (Weight.grad v F z k) (liftPoint T q₀ a)))⁻¹
  rw [Weight.hessian v F z k hv dk _ hia]

#print axioms radial_divergence
end PolarVolumes.LocalLift.Sobolev
