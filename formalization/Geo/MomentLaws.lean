import Geo.Results
noncomputable section
namespace Geo.Forward
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 3500
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
open P2B P3A


open Geo.Transport

theorem momentLaws (h : Link k D g ξ η a b ν) (d : RealData D g ξ a) (y : M) :
    let _ := h.coneAction
    let μ := h.μ d
    ∃ (_ : ChartedSpace Model (ℝ × M)) (_ : IsManifold 𝓘(ℝ,Model) ∞ (ℝ × M))
      (t : Base (ℝ × M) Model) (c : AtUnit t b μ radius),
      t.p = inclusion y ∧ (∀ g : T, ∀ x, μ (g • x) = μ x) ∧
      (∀ x, μ x b = radius x^2/2) ∧ (∀ z, μ (inclusion z) b = 1/2) ∧
      (∀ x, μ x = radius x^2 • μ (inclusion x.2)) ∧
      ∀ x, let C := c.C x
           ContDiffAt ℝ ∞ (μ ∘ (t.A.c x).symm) C.x ∧
           (∃ B : Model →L[ℝ] Model →L[ℝ] ℝ, HasFDerivAt (P2B.liouville C.Ω C.R) B C.x ∧
              ∀ v w, B v w - B w v = C.Ω C.x v w) ∧
           ∀ u w, let f := fun z => μ ((t.A.c x).symm z) u
                  μ x u = radius x^2/2 * C.eta (C.X u C.x) ∧
                  HasFDerivAt f (-C.Ω C.x (C.X u C.x)) C.x ∧
                  (∀ v, fderiv ℝ f C.x v = C.G (-C.J (C.X u C.x)) v) ∧
                  C.Ω C.x (C.X u C.x) (C.X w C.x) = 0 := by
  let _ := h.coneAction
  let _ := h.action
  obtain ⟨μ,_,_,hs,_,_,fr,he⟩ := h.realize d
  subst μ
  obtain ⟨cs,im,t,c,fw,bw,hy,hg,sm,_⟩ := fr y
  refine ⟨cs,im,t,c,hy,hamiltonian c (i := inclusion) (pr := Prod.snd) hg sm (fun z => Real.exp_zero) ?_⟩
  intro x u
  have law (p : ℝ × M) :
      h.μ d p u = (Real.exp p.1)^2/2 * (c.C p).eta ((c.C p).X u (c.C p).x) := by
    rw [c.evaluation,((c.C p).localMoment u u).1,c.radius]
  have eq := DFunLike.congr_fun (hs x) u
  rw [smul_apply,smul_eq_mul,law x,law (0,x.2)] at eq
  simp only [Real.exp_zero,one_pow] at eq
  apply mul_left_cancel₀ (show (Real.exp x.1)^2/2 ≠ 0 by positivity)
  exact eq.trans (by unfold inclusion;ring)

end Geo.Forward
#print axioms Geo.Forward.momentLaws
