import Fwd.SympMoment
import Results.HGlobalReeb
noncomputable section
namespace Fwd.Symp
open PolarVolumes PolarVolumes.Analytic
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory LinkIntegral
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical Manifold
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 42000
set_option synthInstance.maxHeartbeats 600000


open Dynamics Transfer Flow
open scoped ENNReal

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)



/-- Hamiltonian identity dμ_b(u) = ω(u, X_b) on every chart, including the
coordinate hyperplanes. -/
theorem hamiltonian (b : Space) (x : W) (hx : x ∈ cylinder) :
    DifferentiableAt ℝ (mu c P b) x ∧
    ∀ u : W, fderiv ℝ (mu c P b) x u =
      normalizedOmega (c.choose ∘ P.write) x ![u,Complex.I • trialField P b x] := by
  let A := (eulerMap (fun i => frequency b (P.weights i))).restrictScalars ℝ
  let F := c.choose ∘ P.write
  have hf : ContDiffAt ℝ 2 F x := (c.choose_spec.2.2.2.2.2 P _ hx).1.of_le (by simp)
  have hd := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have h := hd.hasFDerivAt.clm_apply (A.hasFDerivAt (x := x))
  have hμ : mu c P b =ᶠ[𝓝 x] fun y => (1/2:ℝ) • fderiv ℝ F y (A y) := by
    filter_upwards [Patch.open_cylinder.eventually_mem hx] with y hy
    rw [mu_eta c P b y hy,eta_eq,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,neg_neg]
    change fderiv ℝ F y (A y) / 2 = (1/2:ℝ) * fderiv ℝ F y (A y)
    ring
  have hm := (h.const_smul (1/2:ℝ)).congr_of_eventuallyEq hμ
  refine ⟨hm.differentiableAt,fun u => ?_⟩
  have hh := hd.hasFDerivAt.clm_apply ((J.comp A).hasFDerivAt (x := x))
  have he : (fun y => fderiv ℝ F y ((J.comp A) y)) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [Patch.open_cylinder.eventually_mem hx] with y hy
    exact trial_tangent c P b y hy
  have hg := DFunLike.congr_fun (hh.unique ((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).congr_of_eventuallyEq he)) (Complex.I • u)
  have hj : J.comp A (Complex.I • u) = -A u := by
    change Complex.I • eulerMap (fun i => frequency b (P.weights i)) (Complex.I • u) = -(eulerMap (fun i => frequency b (P.weights i)) u)
    rw [map_smul,smul_smul,Complex.I_mul_I,neg_one_smul]
  have hg' : H F x (Complex.I • u) ((J.comp A) x) = fderiv ℝ F x (A u) := by
    change fderiv ℝ F x (J.comp A (Complex.I • u)) + H F x (Complex.I • u) ((J.comp A) x) = 0 at hg
    rw [hj,map_neg] at hg
    linarith
  rw [hm.fderiv,normalized_compatible hf,metric_apply,L]
  change (1/2:ℝ) * (fderiv ℝ F x (A u) + H F x u (A x)) =
    2 * ((H F x u (A x) + H F x (Complex.I • u) ((J.comp A) x)) / 4)
  rw [hg']
  ring

/-- The Hamiltonian cutoff and symplectic density recover exactly the mass
used in the original minimizing functional. -/
theorem cutoff (b : Space) (θ : Space → Space) :
    let w := fun x => fullLog x (θ x)
    let ρ : Measure Space := volume.withDensity fun x =>
      ENNReal.ofReal (Real.sqrt (omegaGram (c.choose ∘ P.write) (P.expo (w x))
        (fun i => fderiv ℂ P.expo (w x) (logFrame i))).det)
    6 * ((ρ.prod volume) ({x | mu c P b (P.expo (w x)) ≤ 1/2} ×ˢ angles)).toReal =
      trialVolume z S.potential b := by
  have hr (x : Space) : logReal (fullLog x (θ x)) = x := by
    ext i
    simp [fullLog,logReal]
  simp only [log_symplectic,mu_gradient,hr,trialVolume,hessianMeasure]
  rfl

#check hamiltonian
#print axioms hamiltonian
#check cutoff
#print axioms cutoff
end Fwd.Symp

