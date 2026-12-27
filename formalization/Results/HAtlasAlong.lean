import Results.HAtlasChange
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral.Intrinsic
open Area Transverse Set Filter Patch Levi Moment
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical
open Levi.Kaehler

set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 18000
variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q R : Patch v)


def Related (t : W) (X Y : W → W) : Prop :=
  ∀ᶠ s in 𝓝 t, Y (P.transition Q s) = fderiv ℝ (P.transition Q) s (X s)

theorem related_derivative {t : W} (h : t ∈ P.overlap Q) {X Y : W → W}
    (hx : DifferentiableAt ℝ X t) (hy : DifferentiableAt ℝ Y (P.transition Q t))
    (hxy : Related P Q t X Y) (u : W) :
    let A := P.transition Q
    let D := fderiv ℝ A t
    fderiv ℝ Y (A t) (D u) = D (fderiv ℝ X t u) + fderiv ℝ (fderiv ℝ A) t u (X t) := by
  intro A D
  have ha : ContDiffAt ℝ 2 A t := (P.analytic_transition Q t h).contDiffAt.restrict_scalars ℝ
  have d := (ha.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have e : (Y ∘ A) =ᶠ[𝓝 t] fun s => fderiv ℝ A s (X s) := hxy
  have eq := e.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp t hy (ha.differentiableAt (by norm_num)),
    (d.hasFDerivAt.clm_apply hx.hasFDerivAt).fderiv] at eq
  exact DFunLike.congr_fun eq u

theorem along_change {t : W} (h : t ∈ P.overlap Q) {X Y : W → W}
    (hx : DifferentiableAt ℝ X t) (hy : DifferentiableAt ℝ Y (P.transition Q t))
    (hxy : Related P Q t X Y) (u : W) :
    let A := P.transition Q
    let D := fderiv ℝ A t
    along (c.choose ∘ Q.write) (D u) Y (A t) =
      D (along (c.choose ∘ P.write) u X t) := by
  dsimp only
  have e : Y (P.transition Q t) = fderiv ℝ (P.transition Q) t (X t) :=
    (show ∀ᶠ s in 𝓝 t, _ from hxy).self_of_nhds
  rw [along,along,e,related_derivative P Q h hx hy hxy,map_add,add_assoc]
  exact congrArg (_ + ·) (connection_change c P Q h u (X t))

#print axioms along_change

end PolarVolumes.Analytic.LinkIntegral.Intrinsic
