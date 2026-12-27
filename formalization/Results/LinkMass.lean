import Results.LinkCoordinates
import Results.MomentNecessity


noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open scoped ContDiff Topology Real Matrix


variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {z : Plane}
  (F : Fan ι) (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
  (hz : z ∈ interior F.body)
  (S : Solution (interior (body v z))) (P : Patch v)
  {Φ : target v → ℝ}

def area (Φ : target v → ℝ) :=
  ∫ s, ∫ a in angles, Real.sqrt (gram S z P Φ s a).det

include hv hz
theorem mass (he : ∀ w : W, ∀ y : target v, (∀ a, y.val a = χ (uniformize w) a.val) →
      Φ y = cone z S.potential (logReal w))
    (hs : ∀ a ∈ cylinder, ContDiffAt ℝ ∞ (Φ ∘ P.write) a) :
    Integrable (fun s => ∫ a in angles, Real.sqrt (gram S z P Φ s a).det) ∧
    area S P Φ / π^3 = 2 * F.polarArea z / 27 := by
  obtain ⟨hi,hm⟩ := S.transfer (Transverse.convex F v hv z) (Transverse.compact F v hv z hz)
    (fun _ => (1:ℝ)) continuous_const
  simp only [mul_one,setIntegral_const,smul_eq_mul,measureReal_def] at hi hm
  rw [Transverse.measure F v hv] at hm
  simp only [area,density S z P he hs,setIntegral_const,measureReal_def,angle_volume,smul_eq_mul]
  refine ⟨(hi.div_const _).const_mul _,?_⟩
  rw [integral_const_mul,integral_div,← hm]
  field_simp
  <;> ring

theorem regular (c : ChartConclusion v z S) :
    BijOn (sectionMap S z P) (univ ×ˢ angles)
      {x | x ∈ Transfer.regularOrbit v ∧ 2 * c.choose x = 1} ∧
    area S P c.choose / π^3 = 2 * F.polarArea z / 27 := by
  have h := c.choose_spec.2.2.2.2
  exact ⟨coordinates S z P h.1,(mass F hv hz S P h.1 (fun a ha => (h.2 P a ha).1)).2⟩

#print axioms regular
end PolarVolumes.Analytic.LinkIntegral
