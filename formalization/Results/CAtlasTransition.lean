import Results.CAtlasAgree
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.RCLike
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open PentagonToric (Vec)
open scoped Topology ContDiff
set_option maxHeartbeats 650000
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {z : Plane}
  {A : Cover I Z4 Plane} {α : ℝ} {s t : Set Plane}

lemma LiftDomain.label_branch (a : LiftDomain v z s) {w : Z4}
    (hw : y w ∈ a.D) (l : ι) (b : Z4 → ℝ) (hb : ContDiffAt ℝ 1 b w)
    (he : ∀ x, b x = Residual.labels v z (liftPoint a.T a.q₀ x) l) :
    ∃ f : Z4 → ℂ, ContDiffAt ℝ 1 f w ∧ ∀ᶠ x in 𝓝 w, radius (f x) = b x := by
  by_cases hi : l = a.i
  · subst l
    exact ⟨fun x => x 0,by fun_prop,Eventually.of_forall fun x =>
      ((he x).trans (a.patch.incident (y x)).1).symm⟩
  by_cases hj : l = a.j
  · subst l
    exact ⟨fun x => x 1,by fun_prop,Eventually.of_forall fun x =>
      ((he x).trans (a.patch.incident (y x)).2).symm⟩
  have hp : 0 < b w := by
    rw [he]
    exact a.patch.restPos _ ⟨hw,y_quadrant w⟩ l (by simp [rest,hi,hj])
  have hs := (contDiffAt_const (c:=(4:ℝ)) |>.mul hb).sqrt (by positivity)
  refine ⟨fun x => (Real.sqrt (4 * b x) : ℂ),Complex.ofRealCLM.contDiff.contDiffAt.comp w hs,?_⟩
  filter_upwards [hb.continuousAt.eventually (lt_mem_nhds hp)] with x hx
  have h : 0 ≤ 4 * b x := mul_nonneg (by norm_num) (le_of_lt hx)
  simp only [radius,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt h]
  ring

theorem LiftDomain.change_chart (a : LiftDomain v z s) (b : LiftDomain v z t)
    {w : Z4} (hw : y w ∈ a.D) :
    ∃ f : Z4 → Z4, ContDiffAt ℝ 1 f w ∧
      ∀ᶠ x in 𝓝 w, liftPoint b.T b.q₀ (f x) = liftPoint a.T a.q₀ x := by
  let q := liftPoint a.T a.q₀
  let g := corner b.T b.q₀ ∘ q
  have hq : ContDiff ℝ 1 q := (lift_smooth _ _).of_le (by simp)
  have hg : ContDiff ℝ 1 g := b.T.toContinuousLinearEquiv.contDiff.comp (hq.sub contDiff_const)
  have h (i : Fin 2) : ContDiffAt ℝ 1 (fun x => g x i) w := by fun_prop
  obtain ⟨u,hu,eu⟩ := a.label_branch hw b.i _ (h 0) (fun x => (b.patch.matchLabels (q x)).1.symm)
  obtain ⟨v',hv,ev⟩ := a.label_branch hw b.j _ (h 1) (fun x => (b.patch.matchLabels (q x)).2.symm)
  let f : Z4 → Z4 := fun x => ![u x,v' x]
  refine ⟨f,contDiffAt_pi.mpr (fun i => ?_),?_⟩
  · fin_cases i
    · exact hu
    · exact hv
  filter_upwards [eu,ev] with x hx hy
  have eq : y (f x) = g x := by
    funext i
    fin_cases i
    · exact hx
    · exact hy
  rw [liftPoint,eq]
  simp [g,fromCorner,corner,q]

#print axioms LiftDomain.change_chart
end PolarVolumes.LocalLift