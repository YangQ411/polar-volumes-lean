import Results.HTrialMoment
import Results.HLogDerivative
import Results.HGlobalVolume
import Results.HReebMain
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)



open Comparison
/-- Six times cone metric volume below the Hamiltonian cutoff.
The independent angle argument will allow any measurable angular representative. -/
def hamiltonianMass (b : Space) (θ : Space → Space) : ℝ :=
  let w := fun x => fullLog x (θ x)
  let μ : Measure Space := volume.withDensity fun x =>
    ENNReal.ofReal (Real.sqrt (logGram c P (w x)).det)
  let H := fun x => eta (c.choose ∘ P.write) (P.expo (w x))
    ![Complex.I • trialField P b (P.expo (w x))]
  6 * ((μ.prod volume) ({x | H x ≤ 1} ×ˢ angles)).toReal

theorem hamiltonian_mass (b : Space) (θ : Space → Space) :
    hamiltonianMass c P b θ = trialVolume z S.potential b := by
  have hr (x : Space) : logReal (fullLog x (θ x)) = x := by
    ext i
    simp [fullLog,logReal]
  have he : {x | eta (c.choose ∘ P.write) (P.expo (fullLog x (θ x)))
      ![Complex.I • trialField P b (P.expo (fullLog x (θ x)))] ≤ 1} =
      gradient (cone z S.potential) ⁻¹' {u | ReebSlice.pairing b u ≤ 1/2} := by
    ext x
    simp only [mem_setOf_eq,mem_preimage,trial_moment,hr]
    constructor <;> intro h <;> linarith
  simp only [hamiltonianMass,he,log_density,hr,trialVolume,hessianMeasure]

def GeometricMinimum : Prop :=
  ReebSlice.Minimizes v (direction z) ∧ ContactTorus c cov hp ∧
  (∃! μ, RiemannianMeasure c cov hp μ) ∧
  (∀ μ, RiemannianMeasure c cov hp μ →
    coneMeasure c μ (Transfer.regularOrbit v)ᶜ = 0 ∧
    (μ univ).toReal = trialVolume z S.potential (direction z)) ∧
  ∀ P : Patch v,
    BijOn (fullMap P) (univ ×ˢ angles) (Transfer.regularOrbit v) ∧
    (∀ (s θ : Space) (i : Fin 3 ⊕ Fin 3),
      HasDerivAt (fun t : ℝ => P.expo (fullLog (s+t • (logBasis i).1) (θ+t • (logBasis i).2)))
        (fderiv ℂ P.expo (fullLog s θ) (logFrame i)) 0) ∧
    (∀ w, Real.sqrt (logGram c P w).det = (hessian (cone z S.potential) (logReal w)).det) ∧
    ∀ b ∈ ReebSlice.slice v,
      (∀ a, HasDerivAt (fun s : ℝ => P.diagonal (compact (Flow.flow b (Transfer.turns s))) a)
        (Complex.I • trialField P b a) 0) ∧
      (∀ w, eta (c.choose ∘ P.write) (P.expo w) ![Complex.I • trialField P b (P.expo w)] =
        2 * ReebSlice.pairing b (gradient (cone z S.potential) (logReal w))) ∧
      ∀ θ, hamiltonianMass c P b θ = 6 * (2*π)^3 * (volume (ReebSlice.cut v b)).toReal ∧
        hamiltonianMass c P (direction z) θ ≤ hamiltonianMass c P b θ ∧
        (hamiltonianMass c P (direction z) θ = hamiltonianMass c P b θ ↔ b = direction z)

theorem geometric_minimum [Nonempty ι] (F : Fan ι)
    (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
    {r n : ℕ} {o : Set Flow.T₃} (hs : EinsteinSection c cov hp F r n)
    (h : Comparison.Statement F z r n o) (m : ReebSlice.Minimizes v (direction z))
    (hc : ContactTorus c cov hp) : GeometricMinimum c cov hp := by
  refine ⟨m,hc,riemannian_unique c cov hp F hs,?_,?_⟩
  · intro μ hμ
    have H := exact_volume c cov hp F hv hs h μ hμ
    exact ⟨H.2.2.1,H.2.2.2.2.2.2.1⟩
  intro Q
  refine ⟨cone_coordinates Q,log_differential Q,log_density c Q,?_⟩
  intro b hb
  refine ⟨trial_derivative Q b,trial_moment c Q b,?_⟩
  intro θ
  rw [hamiltonian_mass,hamiltonian_mass]
  exact ⟨trial_mass F hv h.1 S b,trial_unique F hv h.1 S m b hb⟩

end PolarVolumes.Analytic.LinkIntegral
