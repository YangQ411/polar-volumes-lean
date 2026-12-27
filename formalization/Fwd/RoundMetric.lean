import Fwd.RoundAction
open MeasureTheory Set Metric
open scoped Real ContDiff Manifold Matrix InnerProductSpace
noncomputable section
namespace Fwd.Round
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000
local instance fiveMetric : Fact (Module.finrank ℝ E = 5+1) := ⟨rank⟩

abbrev T (x : S) := TangentSpace (𝓡 5) x

def embed (x : S) : T x →L[ℝ] E :=
  mvfderiv (𝓡 5) (Subtype.val : S → E) x

theorem faithful (x : S) : Function.Injective (embed x) :=
  injective_mvfderiv_subtypeVal_sphere x

theorem tangent (x : S) (v : E) : (∃ u : T x, embed x u = v) ↔ ⟪x.val,v⟫_ℝ = 0 := by
  change v ∈ (embed x).range ↔ _
  rw [show (embed x).range = _ from range_mvfderiv_subtypeVal (n:=5) x,Submodule.mem_orthogonal_singleton_iff_inner_right]

theorem orth (x : S) (v : T x) : ⟪x.val,embed x v⟫_ℝ = 0 := (tangent x _).mp ⟨v,rfl⟩

theorem unit (x : S) : ⟪x.val,x.val⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp x.property,one_pow]

def g (x : S) (u v : T x) : ℝ := ⟪embed x u,embed x v⟫_ℝ

theorem metric (x : S) :
    (∀ u v, g x u v = g x v u) ∧ (∀ u, u ≠ 0 → 0 < g x u u) ∧
    (∀ u v w, g x u (v+w) = g x u v + g x u w) ∧
    (∀ u v (a : ℝ), g x u (a • v) = a*g x u v) := by
  refine ⟨fun _ _ => real_inner_comm _ _,fun u hu => ?_,?_,?_⟩
  · rw [g,real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hu (faithful x (h.trans (map_zero _).symm))))
  · simp [g,inner_add_right]
  · simp [g,real_inner_smul_right]

theorem J2 (u : E) : Complex.I • Complex.I • u = -u := by
  simp [smul_smul]

theorem Jiso (u v : E) : ⟪Complex.I • u,Complex.I • v⟫_ℝ = ⟪u,v⟫_ℝ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← smul_add,real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two u v]
  simp only [norm_smul,Complex.norm_I,one_mul]

theorem skew (u v : E) : ⟪Complex.I • u,v⟫_ℝ = -⟪u,Complex.I • v⟫_ℝ := by
  rw [← Jiso (Complex.I • u),J2,inner_neg_left]

theorem Jtan (x : S) : ⟪x.val,Complex.I • x.val⟫_ℝ = 0 := by
  have h := skew x.val x.val
  rw [real_inner_comm] at h
  linarith

def reeb (x : S) : T x := ((tangent x _).mpr (Jtan x)).choose
theorem generator (x : S) : embed x (reeb x) = Complex.I • x.val :=
  ((tangent x _).mpr (Jtan x)).choose_spec

def contact (x : S) (v : T x) : ℝ := g x (reeb x) v
def dcontact (x : S) (u v : T x) : ℝ := 2 * ⟪Complex.I • embed x u, embed x v⟫_ℝ

theorem Reeb (x : S) : contact x (reeb x) = 1 ∧ ∀ v, dcontact x (reeb x) v = 0 := by
  constructor
  · rw [contact,g,generator,Jiso,unit]
  · intro v
    rw [dcontact,generator,J2,inner_neg_left,orth]
    simp

theorem horizontal (x : S) (u : T x) (hu : contact x u = 0) (hne : u ≠ 0) :
    ∃ v, contact x v = 0 ∧ 0 < dcontact x u v := by
  rw [contact,g,generator,skew,neg_eq_zero] at hu
  obtain ⟨v,hv⟩ := (tangent x _).mpr hu
  refine ⟨v,?_,?_⟩
  · rw [contact,g,generator,hv,Jiso,orth]
  · rw [dcontact,hv,Jiso]
    exact mul_pos (by norm_num) ((metric x).2.1 u hne)

theorem unique (x : S) (u : T x) (hu : contact x u = 1) (hd : ∀ v, dcontact x u v = 0) :
    u = reeb x := by
  by_contra hn
  have h : contact x (u - reeb x) = 0 := by
    simp only [contact,g,map_sub,inner_sub_right]
    exact sub_eq_zero.mpr (hu.trans (Reeb x).1.symm)
  obtain ⟨v,_,hv⟩ := horizontal x _ h (sub_ne_zero.mpr hn)
  rw [dcontact,map_sub,smul_sub,inner_sub_left,mul_sub] at hv
  exact (ne_of_gt hv) (sub_eq_zero.mpr ((hd v).trans ((Reeb x).2 v).symm))

theorem cone (x : S) (u v : T x) (r s t : ℝ) :
    ⟪s • x.val + r • embed x u, t • x.val + r • embed x v⟫_ℝ = s*t + r^2 * g x u v := by
  have h : ⟪embed x u,x.val⟫_ℝ = 0 := by rw [real_inner_comm,orth]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    h,orth,unit,g]
  ring

def J : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E

def form : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp J

theorem restrict_form (x : S) (v : T x) : form x.val (embed x v) = contact x v := by
  rw [contact,g,generator]
  rfl

theorem exterior (x : S) (u v : T x) :
    (fderiv ℝ form x.val (embed x u)) (embed x v) -
    (fderiv ℝ form x.val (embed x v)) (embed x u) = dcontact x u v := by
  rw [ContinuousLinearMap.fderiv,dcontact]
  change ⟪Complex.I • embed x u,embed x v⟫_ℝ - ⟪Complex.I • embed x v,embed x u⟫_ℝ = _
  rw [skew (embed x v),real_inner_comm (Complex.I • embed x u)]
  ring

def shape (x : S) (w : T x) : T x →ₗ[ℝ] ℝ :=
  ((innerSL ℝ (embed x w)).comp (embed x)).toLinearMap

def gauss (x : S) (y w : T x) : T x →ₗ[ℝ] T x :=
  g x y w • LinearMap.id - (shape x w).smulRight y

theorem shape_apply (x : S) (w u : T x) : shape x w u = g x u w :=
  real_inner_comm (embed x u) (embed x w)

theorem gauss_formula (x : S) (y w u : T x) :
    embed x (gauss x y w u) =
    g x y w • embed x u - g x u w • embed x y := by
  simp [gauss,shape_apply]

theorem trace (x : S) (y w : T x) :
    LinearMap.trace ℝ (T x) (gauss x y w) = 4 * g x y w := by
  have fin : Module.finrank ℝ (T x) = 5 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 5
    simp
  rw [gauss,map_sub,map_smul,LinearMap.trace_id,LinearMap.trace_smulRight,shape_apply,fin]
  simp [smul_eq_mul]
  ring

#check T
#print axioms T
#check embed
#print axioms embed
#check faithful
#print axioms faithful
#check tangent
#print axioms tangent
#check orth
#print axioms orth
#check unit
#print axioms unit
#check g
#print axioms g
#check metric
#print axioms metric
#check J2
#print axioms J2
#check Jiso
#print axioms Jiso
#check skew
#print axioms skew
#check Jtan
#print axioms Jtan
#check reeb
#print axioms reeb
#check generator
#print axioms generator
#check contact
#print axioms contact
#check dcontact
#print axioms dcontact
#check Reeb
#print axioms Reeb
#check horizontal
#print axioms horizontal
#check unique
#print axioms unique
#check cone
#print axioms cone
#check J
#print axioms J
#check form
#print axioms form
#check restrict_form
#print axioms restrict_form
#check exterior
#print axioms exterior
#check shape
#print axioms shape
#check gauss
#print axioms gauss
#check shape_apply
#print axioms shape_apply
#check gauss_formula
#print axioms gauss_formula
#check trace
#print axioms trace
end Fwd.Round
