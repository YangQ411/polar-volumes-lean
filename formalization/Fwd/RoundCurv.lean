import Fwd.RoundMetric
open MeasureTheory Set Metric
open scoped Real ContDiff Manifold Matrix InnerProductSpace
noncomputable section
namespace Fwd.Round
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000
local instance fiveCurv : Fact (Module.finrank ℝ E = 5+1) := ⟨rank⟩

def proj (p v : E) := v - ⟪p,v⟫_ℝ • p

def lc (X Y : E → E) (p : E) := proj p (fderiv ℝ Y p (X p))

def bracket (X Y : E → E) (p : E) := fderiv ℝ Y p (X p) - fderiv ℝ X p (Y p)

def curve (X Y Z : E → E) (p : E) := lc X (lc Y Z) p - lc Y (lc X Z) p - lc (bracket X Y) Z p

theorem proj_orth (x : S) (v : E) : ⟪x.val,proj x.val v⟫_ℝ = 0 := by
  simp [proj,inner_sub_right,real_inner_smul_right]

theorem proj_sub (p v w : E) : proj p (v-w) = proj p v - proj p w := by
  simp only [proj,inner_sub_right,sub_smul]
  abel

theorem proj_normal (x : S) (r : ℝ) : proj x.val (r • x.val) = 0 := by
  simp [proj,real_inner_smul_right]

theorem proj_tan (p v : E) (h : ⟪p,v⟫_ℝ = 0) (r : ℝ) : proj p (r • v) = r • v := by
  simp [proj,real_inner_smul_right,h]

theorem torsion (X Y : E → E) (p : E) : lc X Y p - lc Y X p = proj p (bracket X Y p) :=
  (proj_sub _ _ _).symm

theorem compatibility (x : S) (X Y Z : E → E) (hy : ⟪x.val,Y x.val⟫_ℝ = 0)
    (hz : ⟪x.val,Z x.val⟫_ℝ = 0) (dy : DifferentiableAt ℝ Y x.val)
    (dz : DifferentiableAt ℝ Z x.val) :
    fderiv ℝ (fun p => ⟪Y p,Z p⟫_ℝ) x.val (X x.val) =
    ⟪lc X Y x.val,Z x.val⟫_ℝ + ⟪Y x.val,lc X Z x.val⟫_ℝ := by
  rw [fderiv_inner_apply ℝ dy dz,lc,lc,proj,proj,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,hz,real_inner_comm x.val,hy]
  ring

theorem twice (x : S) (X Y Z : E → E) (hX : ⟪x.val,X x.val⟫_ℝ = 0)
    (hY : DifferentiableAt ℝ Y x.val) (hZ : ContDiffAt ℝ 2 Z x.val) :
    lc X (lc Y Z) x.val =
    proj x.val (fderiv ℝ Z x.val (fderiv ℝ Y x.val (X x.val)) +
      fderiv ℝ (fderiv ℝ Z) x.val (X x.val) (Y x.val)) -
    ⟪x.val,fderiv ℝ Z x.val (Y x.val)⟫_ℝ • X x.val := by
  have a := ((hZ.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt.clm_apply
    hY.hasFDerivAt
  have b := (differentiableAt_id (𝕜:=ℝ) (x:=x.val)).inner ℝ a.differentiableAt
  have c := b.hasFDerivAt.smul (hasFDerivAt_id x.val)
  change proj x.val (fderiv ℝ (fun p => fderiv ℝ Z p (Y p) - ⟪p,fderiv ℝ Z p (Y p)⟫_ℝ • p)
    x.val (X x.val)) = _
  erw [(a.fun_sub c).fderiv]
  simp only [sub_apply,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,ContinuousLinearMap.id_apply,id_eq,proj_sub]
  rw [← sub_neg_eq_add (⟪x.val,fderiv ℝ Z x.val (Y x.val)⟫_ℝ • X x.val),
    proj_sub,← neg_smul,proj_normal,sub_zero,proj_tan _ _ hX]

theorem field (x : S) (Z : E → E) (hz : ∀ p : S, ⟪p.val,Z p.val⟫_ℝ = 0)
    (hZ : DifferentiableAt ℝ Z x.val) (u : T x) :
    ⟪x.val,fderiv ℝ Z x.val (embed x u)⟫_ℝ = -⟪embed x u,Z x.val⟫_ℝ := by
  let f : E → ℝ := fun p => ⟪p,Z p⟫_ℝ
  have a : DifferentiableAt ℝ f x.val := (differentiableAt_id (x:=x.val)).inner ℝ hZ
  have d := (smooth.2.2.2.2.2.2 x).mdifferentiableAt (by simp)
  have c : mvfderiv (𝓡 5) (f ∘ (Subtype.val : S → E)) x u =
      fderiv ℝ f x.val (embed x u) := by
    rw [mvfderiv_comp_apply x a.mdifferentiableAt d,mvfderiv_eq_fderiv]
    rfl
  rw [show f ∘ (Subtype.val : S → E) = fun _ => 0 from funext hz,mvfderiv_const] at c
  have w := fderiv_inner_apply ℝ (differentiableAt_id (x:=x.val)) hZ (embed x u)
  change 0 = fderiv ℝ (fun p => ⟪id p,Z p⟫_ℝ) x.val (embed x u) at c
  rw [w,fderiv_id] at c
  exact eq_neg_of_add_eq_zero_left c.symm

theorem extension (x : S) (u : T x) :
    ∃ X : E → E, X x.val = embed x u ∧ (∀ p : S, ⟪p.val,X p.val⟫_ℝ = 0) ∧
      ContDiff ℝ ∞ X := by
  refine ⟨fun p => proj p (embed x u),?_,fun p => proj_orth p _,?_⟩
  · simp [proj,orth]
  · unfold proj
    exact contDiff_const.sub (((contDiff_id.inner ℝ contDiff_const)).smul contDiff_id)

theorem Gauss (x : S) (u y w : T x) (X Y Z : E → E)
    (hx : X x.val = embed x u) (hy : Y x.val = embed x y) (hw : Z x.val = embed x w)
    (hX : DifferentiableAt ℝ X x.val) (hY : DifferentiableAt ℝ Y x.val)
    (hZ : ContDiffAt ℝ 2 Z x.val) (hz : ∀ p : S, ⟪p.val,Z p.val⟫_ℝ = 0) :
    curve X Y Z x.val = embed x (gauss x y w u) := by
  have tx : ⟪x.val,X x.val⟫_ℝ = 0 := hx.symm ▸ orth x u
  have ty : ⟪x.val,Y x.val⟫_ℝ = 0 := hy.symm ▸ orth x y
  have f := field x Z hz (hZ.differentiableAt (by simp))
  rw [curve,twice x X Y Z tx hY hZ,twice x Y X Z ty hX hZ,
    (hZ.isSymmSndFDerivAt (by simp)).eq (X x.val) (Y x.val),lc,bracket,map_sub,
    hx,hy,f y,f u,hw,neg_smul,neg_smul,gauss_formula]
  unfold g
  simp only [proj,inner_add_right,inner_sub_right,add_smul,sub_smul]
  abel

def Riemann (x : S) (y w : T x) (B : T x →ₗ[ℝ] T x) : Prop :=
  ∀ (u : T x) (X Y Z : E → E), X x.val = embed x u → Y x.val = embed x y → Z x.val = embed x w →
    DifferentiableAt ℝ X x.val → DifferentiableAt ℝ Y x.val → ContDiffAt ℝ 2 Z x.val →
    (∀ p : S, ⟪p.val,Z p.val⟫_ℝ = 0) → curve X Y Z x.val = embed x (B u)

theorem curvature_iff (x : S) (y w : T x) (B : T x →ₗ[ℝ] T x) :
    Riemann x y w B ↔ B = gauss x y w := by
  constructor
  · intro h
    apply LinearMap.ext
    intro u
    obtain ⟨X,hx,_,dx⟩ := extension x u
    obtain ⟨Y,hy,_,dy⟩ := extension x y
    obtain ⟨Z,hw,hz,dz⟩ := extension x w
    have a := dx.differentiable (by simp) x.val
    have b := dy.differentiable (by simp) x.val
    have c : ContDiffAt ℝ 2 Z x.val := dz.contDiffAt.of_le (by simp)
    exact faithful x ((h u X Y Z hx hy hw a b c hz).symm.trans (Gauss x u y w X Y Z hx hy hw a b c hz))
  · rintro rfl
    exact fun u X Y Z => Gauss x u y w X Y Z

theorem einstein (x : S) (y w : T x) :
    (∃! B, Riemann x y w B) ∧
    ∀ B, Riemann x y w B → LinearMap.trace ℝ (T x) B = 4*g x y w := by
  simp only [curvature_iff]
  exact ⟨⟨_,rfl,fun _ h => h⟩,fun _ h => h.symm ▸ trace x y w⟩

#check proj
#print axioms proj
#check lc
#print axioms lc
#check bracket
#print axioms bracket
#check curve
#print axioms curve
#check proj_orth
#print axioms proj_orth
#check proj_sub
#print axioms proj_sub
#check proj_normal
#print axioms proj_normal
#check proj_tan
#print axioms proj_tan
#check torsion
#print axioms torsion
#check compatibility
#print axioms compatibility
#check twice
#print axioms twice
#check field
#print axioms field
#check extension
#print axioms extension
#check Gauss
#print axioms Gauss
#check Riemann
#print axioms Riemann
#check curvature_iff
#print axioms curvature_iff
#check einstein
#print axioms einstein
end Fwd.Round
