import Results.ReebOrbit
import Results.IntrinsicCone

noncomputable section
namespace PolarVolumes.Analytic
open Area Moment Comparison Flow Set Filter Patch Levi
open PentagonToric (Vec)
open scoped ContDiff Topology ComplexOrder

namespace Levi
def eta (f : W → ℝ) : W → W [⋀^Fin 1]→L[ℝ] ℝ := (4:ℝ) • dc f

def ReebAt (f : W → ℝ) (a u : W) : Prop :=
  fderiv ℝ f a u = 0 ∧ eta f a ![u] = 1 ∧
  ∀ w, fderiv ℝ f a w = 0 → extDeriv (eta f) a ![u,w] = 0

theorem eta_eq (f : W → ℝ) (a u : W) :
    eta f a ![u] = -fderiv ℝ f a (Complex.I • u) := by
  change 4 * dc f a ![u] = _
  rw [dc_apply]
  simp
  ring

theorem d_eta (f : W → ℝ) (a u w : W) :
    extDeriv (eta f) a ![u,w] = 2 * normalizedOmega f a ![u,w] := by
  rw [eta,extDeriv_smul,two_form_apply]
  change 4 * omega f a ![u,w] = _
  ring

variable {f : W → ℝ} {a : W}

theorem reeb_iff (hf : ContDiffAt ℝ 2 f a) (hp : (matrix f a).PosDef)
    (R : W) (hu : fderiv ℝ f a R = 1) (ht : fderiv ℝ f a (Complex.I • R) = 0)
    (hr : ∀ w, normalizedMetric f a R w = fderiv ℝ f a w) (u : W) :
    ReebAt f a u ↔ u = Complex.I • R := by
  have actual : ReebAt f a (Complex.I • R) := by
    refine ⟨ht,?_,?_⟩
    · rw [eta_eq,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,hu,neg_neg]
    intro w hw
    rw [d_eta,normalized_associated hf,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,
      neg_apply,hr,hw,neg_zero,mul_zero]
  refine ⟨?_,fun h => h.symm ▸ actual⟩
  intro h
  let d := u - Complex.I • R
  have hd : fderiv ℝ f a (Complex.I • d) = 0 := by
    have e := h.2.1
    rw [eta_eq] at e
    unfold d
    rw [smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,map_sub,map_neg,hu]
    linarith
  have e := h.2.2 _ hd
  have e' := actual.2.2 _ hd
  rw [d_eta,normalized_compatible hf] at e e'
  by_contra hn
  have p := (normalized_positive hf hp d (sub_ne_zero.mpr hn)).1
  change 0 < normalizedMetric f a (u - Complex.I • R) d at p
  rw [map_sub (normalizedMetric f a),sub_apply] at p
  linarith

end Levi

namespace Dynamics
variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Transverse.Solution (interior (Transverse.body v z))}

theorem reeb_velocity (c : ChartConclusion v z S) (P : Patch v)
    (x : UnitLevel c.choose) (s : ℝ)
    (hx : (orbit c.choose c.choose_spec.2.1 z s x).val ∈ P.source) :
    let γ := fun t : ℝ => P.read (orbit c.choose c.choose_spec.2.1 z t x).val
    let f := c.choose ∘ P.write
    HasDerivAt γ (deriv γ s) s ∧
      ∀ u : W, ReebAt f (γ s) u ↔ u = deriv γ s := by
  intro γ f
  have vel := orbit_velocity c.choose_spec.2.1 P x s hx
  have e : deriv γ s = Complex.I • P.eulerField z (γ s) := vel.deriv
  rw [e]
  refine ⟨vel,?_⟩
  have ha : γ s ∈ cylinder := hx
  have hc := c.choose_spec.2.2.2.2.2 P
  have hs (a) (h : a ∈ cylinder) := (hc a h).1
  have hr := c.choose_spec.2.2.1
  have hi := c.choose_spec.2.1
  have hu : 2 * f (γ s) = 1 := by
    simp only [γ,f,Function.comp_apply,P.write_read _ hx]
    exact (orbit c.choose hi z s x).property
  exact reeb_iff ((hs _ ha).of_le (by simp)) (hc _ ha).2.2.2.2.2.1 _
    ((P.radial_df z _ hs hr _ ha).trans hu) (P.angular_df z _ hs hi _ ha)
    (P.chart_radial_metric z _ hs hr hi _ ha).1

#print axioms reeb_velocity
end Dynamics
end PolarVolumes.Analytic
