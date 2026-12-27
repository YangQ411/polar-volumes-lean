import Results.GTerminalData
import Results.GTerminalShift
import Results.GTerminalScaling
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter Input Label
open PentagonToric (Vec)
open scoped Topology ContDiff
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 440000


open ConeHessian
variable {ι I : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (H : Genuine v z A)


variable [Nonempty ι]

/-- The normalized terminal pair, scalar and labelled data all refer to the same solution.
The cone input uses the shifted potential, and the transverse equation uses its rescaling. -/
structure TerminalPair (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body) (T : PathData (body v z) φ₀ p₀)
    (f : Plane → ℝ) (p : Plane → Plane) (c : ℝ) (D : Label.Data v F z) : Prop where
  primal : Primal (body v z) f p
  normalized : Normalized f φ₀ p₀
  equation : Equation f φ₀ p p₀ 1 c
  reconstructed : Reconstructed height hv T.target f p
  smooth : ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ p
  image : range p = interior (body v z)
  density : ∀ x, jacobian p x = 9 * Real.exp (c - 3 * f x)
  shifted : Primal (body v z) (fun x => f x - c/3) p
  shiftedSmooth : ContDiff ℝ ∞ (fun x => f x - c/3)
  shiftedDensity : ∀ x, jacobian p x = 9 * Real.exp (-3 * (f x - c/3))
  shiftedEquation : Equation (fun x => f x - c/3) φ₀ p p₀ 1 0
  shiftedReconstructed : Reconstructed height hv T.target (fun x => f x - c/3) p
  shiftedDual : ∀ y ∈ body v z, Input.dual (fun x => f x - c/3) y = Input.dual f y + c/3
  regular : Label.Regular v F z D.h D.k
  labelled : ∀ y ∈ body v z, entropy v z y + D.h y = 3 * Input.dual f y + c
  dual : ∀ y ∈ body v z, Input.dual (D.primal hz hv height).ψ y = entropy v z y + D.h y
  psi : ∀ x, (D.primal hz hv height).ψ x = 3 * f ((1/3:ℝ) • x) - c
  gradientScale : ∀ x, (D.primal hz hv height).q x = p ((1/3:ℝ) • x)
  hessianScale : ∀ x, (D.primal hz hv height).H x =
    (1/3:ℝ) • LinearMap.toMatrix' (fderiv ℝ p ((1/3:ℝ) • x)).toLinearMap
  transverseSmooth : ContDiff ℝ ∞ (D.primal hz hv height).ψ ∧ ContDiff ℝ ∞ (D.primal hz hv height).q
  potential : (D.primal hz hv height).potential = (fun x => f x - c/3)
  grad : (D.primal hz hv height).grad = p
  hess : ∀ x, (D.primal hz hv height).hess x = LinearMap.toMatrix' (fderiv ℝ p x).toLinearMap
  coneImage : range (gradient (cone z (fun x => f x - c/3))) = interior (GoodCone.dual v)
  coneDensity : ∀ x, (hessian (cone z (fun x => f x - c/3)) x).det = Real.exp (x 2)

def TerminalII (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body) (T : PathData (body v z) φ₀ p₀) : Prop :=
  ∃ (f : Plane → ℝ) (p : Plane → Plane) (c : ℝ) (D : Label.Data v F z),
    TerminalPair height hv hz T f p c D

include H in
theorem path_II_convert {f : Plane → ℝ} {p : Plane → Plane} {c : ℝ}
    (P : Primal (body v z) f p) (N : Normalized f φ₀ p₀) (E : Equation f φ₀ p p₀ 1 c)
    (R : Reconstructed height hv T.target f p) :
    ∃ D : Label.Data v F z, TerminalPair height hv hz T f p c D := by
  obtain ⟨hd,hs,he⟩ := JunctionScale.densities P T.reference E
  obtain ⟨D,hr,hl,hg,hf⟩ := JunctionScale.from_reconstruction height hv hz H R hd
  let S := D.primal hz hv height
  obtain ⟨hp,hq,hh,hH⟩ := JunctionScale.scaling P S hg hf
  have hc := JunctionScale.cone_output hv hz S hp
  have hsm := JunctionScale.smooth_solution height hv R
  exact ⟨D,P,N,E,R,hsm,P.image T.target,hd,P.shift (c/3),hsm.1.sub contDiff_const,
    hs,he,JunctionScale.shift height hv R (c/3),JunctionScale.dual_shift P (c/3),hr,hl,
    fun y hy => (JunctionScale.dual_rescaled P S hf y hy).trans (hl y hy).symm,
    hf,hg,hH,JunctionScale.rescaled_smooth hsm.1 hsm.2 S hg hf,hp,hq,hh,hc.1,hc.2⟩

include H in
theorem path_II_terminal (hs : PathIISolved height hv T 1) :
    TerminalII height hv hz T := by
  obtain ⟨f,p,c,P,N,E,R⟩ := hs
  exact ⟨f,p,c,path_II_convert height hv hz T H P N E R⟩

#check path_II_convert
#check path_II_terminal
#print axioms path_II_convert
#print axioms path_II_terminal
end PolarVolumes.LocalLift
