import Results.GraphInverse

noncomputable section
namespace PolarVolumes.PolyCore
open Area Gap Filter Topology MeasureTheory Set Linearization.Model
open scoped ContDiff

/-- A degree and coefficient majorant on a box of radius R. It need not be sharp. -/
inductive Size (R : ℝ) : ℕ → ℝ → (Plane → ℝ) → Prop
  | const (a : ℝ) : Size R 0 |a| (fun _ => a)
  | coord (i : I) : Size R 1 R (fun x => x i)
  | add {n m a b f g} : Size R n a f → Size R m b g →
      Size R (max n m) (a+b) (fun x => f x+g x)
  | mul {n m a b f g} : Size R n a f → Size R m b g →
      Size R (n+m) (a*b) (fun x => f x*g x)
  | mono {n m a b f} : Size R n a f → n ≤ m → a ≤ b → Size R m b f

variable {R a b : ℝ} {n m : ℕ} {f g : Plane → ℝ}

lemma Size.nonneg (hf : Size R n a f) (hr : 1 ≤ R) : 0 ≤ a := by
  induction hf with
  | const => exact abs_nonneg _
  | coord => exact zero_le_one.trans hr
  | add _ _ x y => exact add_nonneg x y
  | mul _ _ x y => exact mul_nonneg x y
  | mono _ _ h x => exact x.trans h

lemma Size.smooth (hf : Size R n a f) : ContDiff ℝ ∞ f := by
  induction hf with
  | const => exact contDiff_const
  | coord => exact contDiff_apply ℝ _ _
  | add _ _ x y => exact x.add y
  | mul _ _ x y => exact x.mul y
  | mono _ _ _ x => exact x

lemma Size.eval (hf : Size R n a f) {x : Plane} (hx : ‖x‖ ≤ R) : ‖f x‖ ≤ a := by
  induction hf with
  | const => exact le_of_eq (Real.norm_eq_abs _)
  | coord => exact (norm_le_pi_norm x _).trans hx
  | add _ _ u v => exact (norm_add_le _ _).trans (add_le_add u v)
  | mul _ _ u v =>
    rw [norm_mul]
    exact mul_le_mul u v (norm_nonneg _) ((norm_nonneg _).trans u)
  | mono _ _ h u => exact u.trans h

lemma Size.deriv (hf : Size R n a f) (hr : 1 ≤ R) (i : I) :
    Size R n (n*a) (D i f) := by
  induction hf with
  | const c =>
    rw [show D i (fun _ => c) = fun _ => 0 by funext; simp [D]]
    simpa using Size.const (R:=R) 0
  | coord j =>
    rw [show D i (fun x => x j) = fun _ => e i j by
      funext x; rw [D,(hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]; rfl]
    exact (Size.const (R:=R) _).mono (by decide) (by simp [e,Pi.single_apply]; split <;> norm_num <;> linarith)
  | @add n m a b f g u v x y =>
    rw [show D i (fun z => f z + g z) = fun z => D i f z + D i g z from
      funext (d_add (u.smooth.differentiable (by simp)) (v.smooth.differentiable (by simp)) i)]
    refine (x.add y).mono le_rfl ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left n m) (u.nonneg hr))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right n m) (v.nonneg hr))
  | @mul n m a b f g u v x y =>
    rw [show D i (fun z => f z * g z) = fun z => D i f z * g z + f z * D i g z from
      funext (d_mul (u.smooth.differentiable (by simp)) (v.smooth.differentiable (by simp)) i)]
    refine ((x.mul v).add (u.mul y)).mono (by simp) ?_
    push_cast
    exact le_of_eq (by ring)
  | mono u hm hb x =>
    exact x.mono hm (mul_le_mul (by exact_mod_cast hm) hb (u.nonneg hr) (by positivity))

def poly : Subalgebra ℝ (Plane → ℝ) where
  carrier := {f | ∀ R : ℝ, 1 ≤ R → ∃ n a, Size R n a f}
  add_mem' := by
    intro f g u v R hr
    obtain ⟨_,_,x⟩ := u R hr
    obtain ⟨_,_,y⟩ := v R hr
    exact ⟨_,_,x.add y⟩
  mul_mem' := by
    intro f g u v R hr
    obtain ⟨_,_,x⟩ := u R hr
    obtain ⟨_,_,y⟩ := v R hr
    exact ⟨_,_,x.mul y⟩
  algebraMap_mem' c R _ := ⟨_,_,Size.const (R:=R) c⟩

lemma sized (f : poly) : ∀ R : ℝ, 1 ≤ R → ∃ n a, Size R n a f.val := f.property

lemma coordinate (i : I) : (fun x : Plane => x i) ∈ poly :=
  fun R _ => ⟨_,_,Size.coord (R:=R) i⟩

lemma smooth (f : poly) : ContDiff ℝ ∞ f.val := by
  obtain ⟨_,_,h⟩ := sized f 1 le_rfl
  exact h.smooth

def incl : poly →ₗ[ℝ] tests :=
  poly.toSubmodule.subtype.codRestrict tests (fun f => smooth f)

def massMap {K : Set Plane} (hk : IsCompact K) : poly →ₗ[ℝ] L K ℝ :=
  (A hk).comp incl

def diff (i : I) : poly →ₗ[ℝ] poly where
  toFun f := ⟨D i f.val,by
    intro R hr
    obtain ⟨_,_,h⟩ := sized f R hr
    exact ⟨_,_,h.deriv hr i⟩⟩
  map_add' f g := Subtype.ext (funext (d_add ((smooth f).differentiable (by simp))
    ((smooth g).differentiable (by simp)) i))
  map_smul' c f := Subtype.ext (funext (d_const ((smooth f).differentiable (by simp)) c i))

def term (i j : I) (b : poly) : poly →ₗ[ℝ] poly :=
  (diff i).comp ((LinearMap.mul ℝ poly b).comp (diff j))

def elliptic (b : I → I → poly) : poly →ₗ[ℝ] poly :=
  -(term 0 0 (b 0 0) + term 0 1 (b 0 1) + term 1 0 (b 1 0) + term 1 1 (b 1 1))

#print axioms Size.deriv
end PolarVolumes.PolyCore
