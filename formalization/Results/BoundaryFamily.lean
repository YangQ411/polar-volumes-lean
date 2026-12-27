import Results.BoundaryPatch

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Input Set Matrix MeasureTheory Filter
open scoped ContDiff MatrixOrder Topology
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {T : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane} {i j : ι} {D : Set Plane}

variable (P : Patch v z T q₀ i j D)
    {k : Plane → Plane} (dk : ∀ q ∈ body v z, ContDiffAt ℝ ∞ k q)

variable [Nonempty ι]
    (U V : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)
    (hV : V.g = Reference.g v F z)

include hv P dk hU hV in
theorem Patch.family {f g : Plane → ℝ} {B R : ℝ}
    (hz : z ∈ interior F.body)
    (A : Primal (body v z) f U.q) (G : Primal (body v z) g V.q)
    (h : Gap.Trace.Estimate f g B R)
    (w : Polar) (hw : y w ∈ D) :
    let S₀ := referencePart v F z T q₀ i j
    let S := remainder v F z T q₀ i j k
    ((1/B)/(R*B)) • block (L w) (S₀ (y w)) ≤ block (L w) (S (y w)) ∧
    block (L w) (S (y w)) ≤ ((R*B)/(1/B)) • block (L w) (S₀ (y w)) := by
  intro S₀ S
  have hr : ContinuousOn S₀ (D ∩ quadrant) :=
    continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b t ht =>
      (P.reference_smooth F ht a b).continuousAt.continuousWithinAt
  apply family_transfer v F z hv hz U V hV A G h T q₀ D P.domain S₀ S hr (P.cont dk F) _ w hw
  intro t ht ha q
  have hq := P.inside hv ht ha
  rw [hV,hU]
  exact ⟨hq,reference_split v F z hv T q₀ i j P.distinct P.matchLabels t hq,
    corrected_split v F z hv T q₀ i j P.distinct P.matchLabels k dk t hq⟩

#print axioms Patch.family
end PolarVolumes.LocalLift
