import Results.NormalizeJet
import Results.NormalizeTransfer
import Results.NormalizeBase
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open Set Metric Filter
open scoped Topology ContDiff
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 750000

variable {α : ℝ} {a : E → M} {x₀ : E} {U : Set E}

def normalized (ha : smooth a x₀) (hp : (a x₀).PosDef) (hu : U ∈ 𝓝 x₀)
    (hα : 0 < α) (hl : α < 1) (r : ℝ) :=
  normalized_general (W:=FullJet) f0 f1 f2 entries (local_particular hα hl) ha hp hu hα hl r

#check expanded_apply
#check normalized
#print axioms normalized

open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open Area Transverse Input MeasureTheory
open scoped Matrix
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {A : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane} {i j : ι} {D s : Set Plane}
    (P : Patch v z A q₀ i j D)
    {k : Plane → Plane} (dk : ∀ q ∈ body v z, ContDiffAt ℝ ∞ k q)
    (hd : ∀ q ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) q)
    (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)

include hv P dk hd hU in
def patch (hs : IsOpen s)
    (hc : IsCompact (closure (domain A q₀ s)))
    (hm : MapsTo y (closure (domain A q₀ s)) D)
    {w : Z} (hw : w ∈ domain A q₀ s) {α : ℝ} (hα : 0 < α) (hl : α < 1) (r : ℝ) :=
  let h := patch_data hv P dk hd U hU hs hc hm hw
  normalized h.1 h.2.1 h.2.2 hα hl r

#check patch
#print axioms patch
end PolarVolumes.Schauder.Newton.Affine