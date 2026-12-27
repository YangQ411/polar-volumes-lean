import Results.EntropyFrame
import Results.TraceFan
import Results.LogLabelLipschitz

noncomputable section
namespace PolarVolumes.TraceRef
open Area Set Gap Transverse Transverse.Input
open scoped ContDiff Matrix
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {ψ : Plane → ℝ} (V : Barrier (body v z))
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)

include hv in
omit [Fintype ι] in
theorem actual_labels (B : Primal (body v z) ψ V.q) (hψ : ContDiff ℝ ∞ ψ)
    (x : Plane) :
    ell (Residual.rows F z) (fun _ => 1/3) ψ x = Residual.labels v z (V.q x) := by
  funext i
  simp only [ell, Fin.sum_univ_two, directional_D hψ B.directional,
    Residual.rows, Matrix.of_apply, Pi.sub_apply, Residual.labels, hv, lift, dot]
  ring

include hv in
theorem unscaled_gradient (y : Plane) (hy : y ∈ interior (body v z)) (j : I) :
    ∑ i, Residual.rows F z i j * (1 + Real.log (Residual.labels v z y i)) =
    Reference.g v F z y j := by
  simp only [Reference.g, Label.G, Reference.offsetGrad, Pi.smul_apply, Pi.add_apply,
    Finset.sum_apply, smul_eq_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : 0 < GoodCone.form (v i) (lift z y) := Residual.labels_pos v F z y hy hv i
  rw [Label.ℓ, Real.log_mul (by norm_num) hp.ne']
  simp only [Residual.rows, Matrix.of_apply, Residual.labels, Label.normal,
    Pi.smul_apply, smul_eq_mul]
  ring

include hv in
theorem actual_entropy (hw : V.g = Reference.g v F z)
    (B : Primal (body v z) ψ V.q) (hψ : ContDiff ℝ ∞ ψ) :
    Entropy (Residual.rows F z) (fun _ => 1/3) ψ := by
  refine ⟨hψ,?_,?_⟩
  · intro x i
    rw [actual_labels V hv B hψ]
    exact Residual.labels_pos v F z _ (V.mem x) hv i
  · intro x j
    rw [actual_labels V hv B hψ, unscaled_gradient hv _ (V.mem x), ← hw, V.right]

#print axioms actual_labels
#print axioms unscaled_gradient
#print axioms actual_entropy
end PolarVolumes.TraceRef