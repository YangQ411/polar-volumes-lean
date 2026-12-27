import Results.RadialMeasure
import Results.Equivariance

noncomputable section
namespace PolarVolumes.Transfer
open MeasureTheory Area Transverse Moment ConeHessian Set Comparison Flow
open PentagonToric (Vec)
open scoped Real

def frequency (b : Space) (m : Vec) : ℝ :=
  b 0 * m.1 + b 1 * m.2.1 + b 2 * m.2.2

def turns (s : ℝ) := s / (2 * π)

theorem phase (b : Space) (m : Vec) (s : ℝ) :
    chi (flow b (turns s)) m =
      Complex.exp ((s : ℂ) * (frequency b m * Complex.I)) := by
  change (AddCircle.toCircle (m.1 • ((turns s * b 0 : ℝ) : UnitAddCircle) +
    m.2.1 • ((turns s * b 1 : ℝ) : UnitAddCircle) +
    m.2.2 • ((turns s * b 2 : ℝ) : UnitAddCircle)) : ℂ) = _
  rw [← AddCircle.coe_zsmul,← AddCircle.coe_zsmul,← AddCircle.coe_zsmul,
    ← AddCircle.coe_add,← AddCircle.coe_add,AddCircle.toCircle_apply_mk,Circle.coe_exp]
  have e : 2*π/1 * (m.1 • (turns s * b 0) + m.2.1 • (turns s * b 1) +
      m.2.2 • (turns s * b 2)) = s * frequency b m := by
    simp only [turns,frequency,zsmul_eq_mul]
    field_simp
  rw [e,Complex.ofReal_mul,mul_assoc]

theorem scalar_flow (g : ℝ → ℂ) (w : ℂ) (hg : ∀ s, HasDerivAt g (g s * w) s) (s : ℝ) :
    g s = Complex.exp ((s:ℂ) * w) * g 0 := by
  let h := fun t : ℝ => g t * Complex.exp ((t:ℂ) * (-w))
  have he (t : ℝ) : HasDerivAt h 0 t := by
    have dh : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    convert (hg t).mul (dh.mul_const (-w)).cexp using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun x => (he x).differentiableAt)
    (fun x => (he x).deriv) s 0
  simp [h,Complex.exp_neg] at hc
  rw [← hc]
  field_simp [Complex.exp_ne_zero]

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane} {S : Solution (interior (body v z))}
    {L : Type} [MeasurableSpace L] [TopologicalSpace L] [T2Space L]

/-- A continuous torus family on the very link used by radial integration.
The given flow is specified infinitesimally on monomials, in radians. -/
structure ActionData (D : VolumeData v z S L) where
  A : C(T₃, C(L,L))
  ξ : ℝ → C(L,L)
  radial_surj : ∀ y, ∃ r > 0, ∃ l, D.radialChart (r,l) = y
  unit_inj : Function.Injective (fun l => D.radialChart (1,l))
  equivariant : ∀ a r, 0 < r → ∀ l, D.radialChart (r,A a l) = twist a (D.radialChart (r,l))
  initial : ∀ l, ξ 0 l = l
  evolution : ∀ l m s, HasDerivAt (fun t => (D.radialChart (1,ξ t l)).val m)
    ((D.radialChart (1,ξ s l)).val m * (frequency (direction z) m.val * Complex.I)) s

namespace ActionData
variable {D : VolumeData v z S L} (E : ActionData D)

omit [T2Space L] in
theorem identify_flow (s : ℝ) : E.ξ s = E.A (flow (direction z) (turns s)) := by
  ext l
  apply E.unit_inj
  change D.radialChart (1,E.ξ s l) = D.radialChart (1,E.A _ l)
  rw [E.equivariant _ _ zero_lt_one]
  apply Subtype.ext
  funext m
  change _ = chi _ _ * (D.radialChart (1,l)).val m
  rw [phase]
  simpa only [E.initial] using scalar_flow (fun t => (D.radialChart (1,E.ξ t l)).val m)
    _ (E.evolution l m) s

theorem embedding {σ : Reduction.Splitting v} (h : EquivariantBridge σ) :
    Topology.IsClosedEmbedding E.A := by
  obtain ⟨_,_,_,_,_,_,faith⟩ := h
  apply E.A.continuous.isClosedEmbedding
  intro a b e
  apply faith
  intro y
  obtain ⟨r,hr,l,rfl⟩ := E.radial_surj y
  rw [← E.equivariant _ _ hr,← E.equivariant _ _ hr,e]

theorem closure_action {σ : Reduction.Splitting v} (h : EquivariantBridge σ) :
    closure (range E.ξ) = E.A '' closure (range (flow (direction z))) := by
  have hr : range E.ξ = range (E.A ∘ flow (direction z)) := by
    ext g
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨turns s,(E.identify_flow s).symm⟩
    · rintro ⟨s,rfl⟩
      refine ⟨s*(2*π),?_⟩
      rw [E.identify_flow,turns,mul_div_cancel_right₀ _ (by positivity : 2*π ≠ 0)]
      rfl
  rw [hr,range_comp,(E.embedding h).closure_image_eq]

end ActionData

open IntermediateField

def relativeVolume (D : VolumeData v z S L) : ℝ := (D.ν univ).toReal / π^3

def ComparisonResult (D : VolumeData v z S L) (E : ActionData D) (F : Fan ι)
    (r d : ℕ) (O : Set T₃) : Prop :=
  relativeVolume D = 2 * F.polarArea z / 27 ∧
  Comparison.unit F z = 27 * relativeVolume D ∧
  ℚ⟮relativeVolume D⟯ = ℚ⟮F.polarArea z⟯ ∧
  IsIntegral ℚ (relativeVolume D) ∧ Module.finrank ℚ ℚ⟮relativeVolume D⟯ = d ∧
  Nonempty (↥O ≃ₜ ↥(closure (range E.ξ))) ∧
  Module.finrank ℚ ℚ⟮relativeVolume D⟯ ≠ 2^(r-1)

theorem compare [Nonempty ι] (D : VolumeData v z S L) (E : ActionData D) (F : Fan ι)
    (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
    (hc : Analytic.Patch.Covering v) {σ : Reduction.Splitting v}
    (hb : EquivariantBridge σ) {r d : ℕ} {O : Set T₃} (h : Statement F z r d O) :
    ComparisonResult D E F r d O := by
  obtain ⟨hz,_,_,hu,he,_,hF,hi,hd,ho,_,hne⟩ := h
  have ha : relativeVolume D = 2 * F.polarArea z / 27 := volume_ratio D F hv hz hc
  have hb' : relativeVolume D = ratio F z := ha.trans he.symm
  refine ⟨ha,by rw [ha,hu];ring,?_,?_,?_,?_,?_⟩
  · rwa [hb']
  · rwa [hb']
  · rwa [hb']
  · rw [E.closure_action hb,ho]
    exact ⟨(E.embedding hb).toIsEmbedding.homeomorphImage O⟩
  · rwa [hb',hd]

#print axioms ActionData.identify_flow
#print axioms compare
end PolarVolumes.Transfer
