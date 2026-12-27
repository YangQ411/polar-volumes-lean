import Results.EExpoComplex
import Mathlib.Algebra.Star.Subalgebra
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

abbrev Ix := Fin 2
structure Patch where
  dom : Set Z4
  op : IsOpen dom

variable {U : Patch}
def extend (U : Patch) (f : U.dom → ℂ) (x : Z4) : ℂ := by
  classical
  exact if hx : x ∈ U.dom then f ⟨x,hx⟩ else 0

theorem extend_at (f : U.dom → ℂ) (x : U.dom) : extend U f x = f x := by
  simp [extend,x.property]

theorem extend_congr {x : Z4} (hx : x ∈ U.dom) (f : U.dom → ℂ) (g : Z4 → ℂ)
    (h : ∀ y : U.dom, f y = g y) :
    extend U f =ᶠ[𝓝 x] g := by
  filter_upwards [U.op.mem_nhds hx] with y hy
  exact (extend_at f ⟨y,hy⟩).trans (h _)

def smooth (U : Patch) : StarSubalgebra ℂ (U.dom → ℂ) where
  carrier := {f | ∀ x ∈ U.dom, ContDiffAt ℝ ∞ (extend U f) x}
  add_mem' := by
    intro f g hf hg x hx
    exact ((hf x hx).add (hg x hx)).congr_of_eventuallyEq
      (extend_congr hx (f+g) _ (fun y => by simp [extend_at]))
  zero_mem' := by
    intro x hx
    exact (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq (extend_congr hx 0 _ (fun _ => rfl))
  mul_mem' := by
    intro f g hf hg x hx
    exact ((hf x hx).mul (hg x hx)).congr_of_eventuallyEq
      (extend_congr hx (f*g) _ (fun y => by simp [extend_at]))
  one_mem' := by
    intro x hx
    exact (contDiffAt_const (c:=(1:ℂ))).congr_of_eventuallyEq (extend_congr hx 1 _ (fun _ => rfl))
  algebraMap_mem' := by
    intro c x hx
    exact (contDiffAt_const (c:=c)).congr_of_eventuallyEq (extend_congr hx _ _ (fun _ => rfl))
  star_mem' := by
    intro f hf x hx
    exact (Complex.conjCLE.contDiff.contDiffAt.comp x (hf x hx)).congr_of_eventuallyEq
      (extend_congr hx (star f) _ (fun y => by simp [extend_at]))

abbrev Fn (U : Patch) := ↥(smooth U)
def fn (f : Fn U) : Z4 → ℂ := extend U f.val
theorem reg (f : Fn U) {x : Z4} (hx : x ∈ U.dom) : ContDiffAt ℝ ∞ (fn f) x :=
  f.property x hx

def ev (x : U.dom) : Fn U →+* ℂ := (Pi.evalRingHom _ x).comp (smooth U).toSubalgebra.val.toRingHom

theorem ev_fn (x : U.dom) (f : Fn U) : ev x f = fn f x := (extend_at _ _).symm

theorem fn_ext {f g : Fn U} (h : ∀ x : U.dom, ev x f = ev x g) : f = g :=
  Subtype.ext (funext h)

def lift (f : Z4 → ℂ) (hf : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ f x) : Fn U :=
  ⟨fun x => f x, fun _ hx => (hf _ hx).congr_of_eventuallyEq
    (extend_congr hx _ _ (fun _ => rfl))⟩

theorem fn_lift {x : Z4} (hx : x ∈ U.dom) (f : Z4 → ℂ)
    (hf : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ f x) :
    fn (lift (U:=U) f hf) =ᶠ[𝓝 x] f := extend_congr hx _ _ (fun _ => rfl)


def cn (a : ℂ) : Fn U := algebraMap ℂ (Fn U) a
@[simp] theorem ev_cn (x : U.dom) (a : ℂ) : ev x (cn a) = a := rfl
@[simp] theorem ev_star (x : U.dom) (f : Fn U) : ev x (star f) = star (ev x f) := rfl

theorem real_diff (f : Fn U) {x : Z4} (hx : x ∈ U.dom) : DifferentiableAt ℝ (fn f) x :=
  (reg f hx).differentiableAt (by simp)

def part (v : Z4) : Fn U →+ Fn U where
  toFun f := lift (fun x => fderiv ℝ (fn f) x v) (fun _ hx =>
    ((reg f hx).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)
  map_zero' := by
    apply fn_ext
    intro x
    change fderiv ℝ (fn (0:Fn U)) x v = 0
    have h : fn (0:Fn U) =ᶠ[𝓝 (x:Z4)] fun _ => 0 := extend_congr x.property _ _ (fun _ => rfl)
    rw [h.fderiv_eq]
    simp
  map_add' f g := by
    apply fn_ext
    intro x
    change fderiv ℝ (fn (f+g)) x v = fderiv ℝ (fn f) x v + fderiv ℝ (fn g) x v
    have h : fn (f+g) =ᶠ[𝓝 (x:Z4)] fun z => fn f z + fn g z :=
      extend_congr x.property _ _ (fun y => by rw [← ev_fn,← ev_fn];rfl)
    rw [h.fderiv_eq, fderiv_fun_add (real_diff f x.property) (real_diff g x.property)]
    rfl

theorem ev_part (v : Z4) (x : U.dom) (f : Fn U) :
    ev x (part v f) = fderiv ℝ (fn f) x v := rfl

@[simp] theorem part_cn (v : Z4) (a : ℂ) : part v (cn a : Fn U) = 0 := by
  apply fn_ext
  intro x
  have h : fn (cn a : Fn U) =ᶠ[𝓝 (x:Z4)] fun _ => a := extend_congr x.property _ _ (fun _ => rfl)
  rw [ev_part,h.fderiv_eq]
  simp

theorem part_mul (v : Z4) (f g : Fn U) :
    part v (f*g) = part v f * g + f * part v g := by
  apply fn_ext
  intro x
  have h : fn (f*g) =ᶠ[𝓝 (x:Z4)] fun z => fn f z * fn g z :=
    extend_congr x.property _ _ (fun y => by rw [← ev_fn,← ev_fn];rfl)
  simp only [map_add,map_mul,ev_part,h.fderiv_eq,
    fderiv_fun_mul (real_diff f x.property) (real_diff g x.property),
    add_apply,smul_apply,smul_eq_mul]
  rw [ev_fn x g,ev_fn x f]
  ring

theorem part_star (v : Z4) (f : Fn U) : part v (star f) = star (part v f) := by
  apply fn_ext
  intro x
  have h : fn (star f) =ᶠ[𝓝 (x:Z4)] Complex.conjCLE ∘ fn f :=
    extend_congr x.property _ _ (fun y => by simp only [Function.comp_apply, ← ev_fn];rfl)
  rw [ev_part,h.fderiv_eq,fderiv_comp _ Complex.conjCLE.differentiableAt (real_diff f x.property),
    Complex.conjCLE.hasFDerivAt.fderiv]
  rfl

theorem ev_part2 (x : U.dom) (v w : Z4) (f : Fn U) :
    ev x (part v (part w f)) = fderiv ℝ (fderiv ℝ (fn f)) x v w := by
  have h : fn (part w f) =ᶠ[𝓝 (x:Z4)] fun y => fderiv ℝ (fn f) y w :=
    extend_congr x.property _ _ (fun _ => rfl)
  rw [ev_part,h.fderiv_eq]
  exact congrArg (fun L : Z4 →L[ℝ] ℂ => L v)
    (((reg f x.property).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
      |>.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) w (x:Z4))).fderiv |>.trans (by simp)

theorem part_swap (v w : Z4) (f : Fn U) : part v (part w f) = part w (part v f) := by
  apply fn_ext
  intro x
  rw [ev_part2,ev_part2]
  exact (reg f x.property).isSymmSndFDerivAt (by simp) v w
end PolarVolumes.LocalLift.Calabi
