import Results.AxisDescent
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace PolarVolumes.LocalLift.Axis
open Filter Set Topology MeasureTheory
open scoped ContDiff

abbrev XY := ℝ × ℝ
def closedQ : Set XY := Ici (0:ℝ) ×ˢ Ici (0:ℝ)
def openQ : Set XY := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
def parity (f : XY → ℝ) : Prop :=
  (∀ a b, f (-a,b) = f (a,b)) ∧ ∀ a b, f (a,-b) = f (a,b)

def dx (f : XY → ℝ) (p : XY) : ℝ := deriv (fun x => f (x,p.2)) p.1
def sx (f : XY → ℝ) (p : XY) : ℝ := step (fun x => f (x,p.2)) p.1
def sy (f : XY → ℝ) (p : XY) : ℝ := sx (f ∘ Prod.swap) p.swap
def down (f : XY → ℝ) (p : XY) : ℝ := f (2 * Real.sqrt p.1,2 * Real.sqrt p.2)

variable {f : XY → ℝ}

lemma dx_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dx f) := by
  have e : dx f = fun p : XY => fderiv ℝ f p (1,0) := by
    funext p
    have h : HasDerivAt (fun t : ℝ => (t,p.2)) (1,0) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (((hf.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt p.1 h).deriv
  rw [e]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma sx_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (sx f) := by
  have h : ContDiff ℝ ∞ (fun p : XY × ℝ => 2 * dx (dx f) (p.1.1*p.2,p.1.2)) :=
    contDiff_const.mul ((dx_smooth (dx_smooth hf)).comp
      (((contDiff_fst.fst).mul contDiff_snd).prodMk contDiff_fst.snd))
  exact h.parametric_intervalIntegral

lemma sx_parity (he : parity f) : parity (sx f) := by
  refine ⟨fun a b => step_even (f := fun x => f (x,b)) (fun x => he.1 x b) a,?_⟩
  intro a b
  change step (fun x => f (x,-b)) a = step (fun x => f (x,b)) a
  rw [show (fun x => f (x,-b)) = fun x => f (x,b) from funext fun x => he.2 x b]

lemma swap_parity (he : parity f) : parity (f ∘ Prod.swap) :=
  ⟨fun a b => he.2 b a,fun a b => he.1 b a⟩

lemma down_cont (hf : ContDiff ℝ ∞ f) : Continuous (down f) :=
  hf.continuous.comp ((continuous_const.mul (Real.continuous_sqrt.comp continuous_fst)).prodMk
    (continuous_const.mul (Real.continuous_sqrt.comp continuous_snd)))

def gradient (f : XY → ℝ) (p : XY) : XY →L[ℝ] ℝ :=
  down (sx f) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
  down (sy f) p • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma contDiff_swap : ContDiff ℝ ∞ (@Prod.swap ℝ ℝ) := contDiff_snd.prodMk contDiff_fst

lemma sy_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (sy f) :=
  (sx_smooth (hf.comp contDiff_swap)).comp contDiff_swap

lemma sy_parity (he : parity f) : parity (sy f) := swap_parity (sx_parity (swap_parity he))

lemma down_open (hf : ContDiff ℝ ∞ f) (he : parity f) (p : XY) (hp : p ∈ openQ) :
    HasFDerivAt (down f) (gradient f p) p := by
  have a : 0 < p.1 := hp.1
  have b : 0 < p.2 := hp.2
  have d : DifferentiableAt ℝ (down f) p :=
    (hf.differentiable (by simp) _).comp p
      (((differentiableAt_fst.sqrt a.ne').const_mul 2).prodMk
        ((differentiableAt_snd.sqrt b.ne').const_mul 2))
  have u : HasDerivAt (fun t : ℝ => (t,p.2)) (1,0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have v : HasDerivAt (fun t : ℝ => (p.1,t)) (0,1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  have ex : fderiv ℝ (down f) p (1,0) = down (sx f) p :=
    (d.hasFDerivAt.comp_hasDerivAt p.1 u).unique
      (descend_pos (f := fun x => f (x,2 * Real.sqrt p.2))
        (hf.comp (contDiff_id.prodMk contDiff_const)) (fun x => he.1 x _) a)
  have ey : fderiv ℝ (down f) p (0,1) = down (sy f) p :=
    (d.hasFDerivAt.comp_hasDerivAt p.2 v).unique
      (descend_pos (f := fun x => f (2 * Real.sqrt p.1,x))
        (hf.comp (contDiff_const.prodMk contDiff_id)) (fun x => he.2 _ x) b)
  have e : fderiv ℝ (down f) p = gradient f p := by
    apply ContinuousLinearMap.ext
    intro x
    have h : x = x.1 • ((1,0):XY) + x.2 • ((0,1):XY) := by ext <;> simp
    nth_rw 1 [h]
    rw [map_add,map_smul,map_smul,ex,ey]
    simp [gradient,mul_comm]
  exact e ▸ d.hasFDerivAt

theorem down_derivative (hf : ContDiff ℝ ∞ f) (he : parity f) (p : XY) :
    HasFDerivWithinAt (down f) (gradient f p) closedQ p := by
  have hc : Continuous (gradient f) :=
    ((down_cont (sx_smooth hf)).smul continuous_const).add
      ((down_cont (sy_smooth hf)).smul continuous_const)
  rw [show closedQ = closure openQ by simp [closedQ,openQ,closure_prod_eq]]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun x hx => (down_open hf he x hx).differentiableAt.differentiableWithinAt)
    ((convex_Ioi (0:ℝ)).prod (convex_Ioi _)) (isOpen_Ioi.prod isOpen_Ioi)
    (fun _ _ => (down_cont hf).continuousWithinAt)
  exact (hc.continuousWithinAt (x := p) (s := openQ)).congr'
    (eventually_nhdsWithin_of_forall fun x hx => (down_open hf he x hx).fderiv.symm)

theorem down_smooth (hf : ContDiff ℝ ∞ f) (he : parity f) :
    ContDiffOn ℝ ∞ (down f) closedQ := by
  have hu : UniqueDiffOn ℝ closedQ := (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero => simpa using (down_cont hf).continuousOn (s := closedQ)
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hu]
    refine ⟨fun x _ => (down_derivative hf he x).differentiableWithinAt,by simp,?_⟩
    have h : ContDiffOn ℝ n (gradient f) closedQ :=
      ((ih (sx_smooth hf) (sx_parity he)).smul contDiffOn_const).add
        ((ih (sy_smooth hf) (sy_parity he)).smul contDiffOn_const)
    exact h.congr fun x hx => (down_derivative hf he x).fderivWithin (hu x hx)

theorem down_value (he : parity f) (a b : ℝ) : down f (a^2/4,b^2/4) = f (a,b) := by
  exact (descend_value (f := fun x => f (x,2 * Real.sqrt (b^2/4))) (fun x => he.1 x _) a).trans
    (descend_value (f := fun y => f (a,y)) (he.2 a) b)

#print axioms down_smooth
#print axioms down_value
end PolarVolumes.LocalLift.Axis
