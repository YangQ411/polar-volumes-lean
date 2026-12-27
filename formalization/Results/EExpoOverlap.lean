import Results.EExpoR
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}

variable {t : Set Plane}

lemma smooth_label (a : LiftDomain v z s) {w : Z4}
    (hw : y w ∈ a.D) (l : ι) (b : Z4 → ℝ) (hb : ContDiffAt ℝ ∞ b w)
    (he : ∀ x, b x = Residual.labels v z (liftPoint a.T a.q₀ x) l) :
    ∃ f : Z4 → ℂ, ContDiffAt ℝ ∞ f w ∧ ∀ᶠ x in 𝓝 w, radius (f x) = b x := by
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

theorem smooth_change (a : LiftDomain v z s) (b : LiftDomain v z t)
    {w : Z4} (hw : y w ∈ a.D) :
    ∃ f : Z4 → Z4, ContDiffAt ℝ ∞ f w ∧
      ∀ᶠ x in 𝓝 w, liftPoint b.T b.q₀ (f x) = liftPoint a.T a.q₀ x := by
  let q := liftPoint a.T a.q₀
  let g := corner b.T b.q₀ ∘ q
  have hq : ContDiff ℝ ∞ q := lift_smooth _ _
  have hg : ContDiff ℝ ∞ g := b.T.toContinuousLinearEquiv.contDiff.comp (hq.sub contDiff_const)
  have h (i : Fin 2) : ContDiffAt ℝ ∞ (fun x => g x i) w := by fun_prop
  obtain ⟨u,hu,eu⟩ := smooth_label a hw b.i _ (h 0) (fun x => (b.patch.matchLabels (q x)).1.symm)
  obtain ⟨v',hv,ev⟩ := smooth_label a hw b.j _ (h 1) (fun x => (b.patch.matchLabels (q x)).2.symm)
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


/-- Transition in the sense of invariant functions. The auxiliary choice of
angles is only a local lift of the same projected point. -/
theorem invariant_transition (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {k : Plane → Plane} (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)
    (a : LiftDomain v z s) (b : LiftDomain v z t)
    {w : Z} (hw : y w ∈ a.D) (ht : liftPoint a.T a.q₀ w ∈ t)
    {g : Z → Z} (hg : InverseJet (coord (R a F k)) w g) :
    let x := coord (R a F k) w
    ∃ (p : Z) (j T : Z → Z), InverseJet (coord (R b F k)) p j ∧
      ContDiffAt ℝ ∞ T x ∧ T x = coord (R b F k) p ∧
      ∀ᶠ y in 𝓝 x, liftPoint b.T b.q₀ (j (T y)) = liftPoint a.T a.q₀ (g y) := by
  intro x
  obtain ⟨f,hf,ef⟩ := smooth_change a b hw
  have e : liftPoint b.T b.q₀ (f w) = liftPoint a.T a.q₀ w := ef.self_of_nhds
  have hb : f w ∈ domain b.T b.q₀ t := by
    change liftPoint b.T b.q₀ (f w) ∈ t
    rwa [e]
  have hr := genuine hv dk hd U hU b (b.valid (subset_closure hb))
  obtain ⟨j,hj⟩ := inverse_exists hr
  have ht' : g x = w := hg.left.self_of_nhds
  have hc : ContDiffAt ℝ ∞ (f ∘ g) x :=
    ContDiffAt.comp x (show ContDiffAt ℝ ∞ f (g x) by rwa [ht']) hg.smooth
  have he : (f ∘ g) x = f w := by rw [Function.comp_apply,ht']
  refine ⟨f w,j,coord (R b F k) ∘ (f ∘ g),hj,?_,by rw [Function.comp_apply,he],?_⟩
  · exact ContDiffAt.comp x (show ContDiffAt ℝ ∞ (coord (R b F k)) ((f ∘ g) x)
      by rw [he]; exact hr.1) hc
  have h₁ : Tendsto g (𝓝 x) (𝓝 w) := ht' ▸ (show ContinuousAt g x from hg.smooth.continuousAt).tendsto
  have h₂ : Tendsto (f ∘ g) (𝓝 x) (𝓝 (f w)) := he ▸ hc.continuousAt.tendsto
  filter_upwards [h₁.eventually ef,h₂.eventually hj.left] with y hy hy'
  rw [Function.comp_apply,hy']
  exact hy

#print axioms invariant_transition
end Expo
end PolarVolumes.LocalLift
