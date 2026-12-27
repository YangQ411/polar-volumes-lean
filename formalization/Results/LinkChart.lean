import Results.ShellSmooth
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace PolarVolumes.Reduction
open Set
open PentagonToric (Vec det)
open scoped ContDiff

variable {ι : Type} [Fintype ι] {v : ι → Vec}

structure Patch (v : ι → Vec) where
  i : ι
  j : ι
  w : Vec
  ne : i ≠ j
  basis : det (v i) (v j) w = 1
  pos : 0 < ∑ k, (det (v k) (v i) (v j) : ℝ)
  dim : Module.finrank ℝ (rowSpace v) = 3

namespace Patch
variable (p : Patch v)

def A (k : ι) := (det (v k) (v p.j) p.w : ℝ)
def B (k : ι) := -(det (v k) (v p.i) p.w : ℝ)
def C (k : ι) := (det (v k) (v p.i) (v p.j) : ℝ)
def twoplane (a b : ℝ) := a • p.A + b • p.B
def lift (a b c : ℝ) :=
  p.twoplane a b + ((c - ∑ k, p.twoplane a b k) / ∑ k, p.C k) • p.C

theorem lift_row (a b c : ℝ) : p.lift a b c ∈ rowSpace v := by
  exact (rowSpace v).add_mem ((rowSpace v).add_mem
    ((rowSpace v).smul_mem a (det_row v _ _))
    ((rowSpace v).smul_mem b ((rowSpace v).neg_mem (det_row v _ _))))
    ((rowSpace v).smul_mem _ (det_row v _ _))

theorem lift_coords (a b c : ℝ) :
    p.lift a b c p.i = a ∧ p.lift a b c p.j = b ∧ ∑ k, p.lift a b c k = c := by
  have h : det (v p.j) (v p.i) p.w = -1 := by
    rw [← p.basis]; unfold det; ring
  have f (u w : Vec) : det u u w = 0 := by unfold det; ring
  have g (u w : Vec) : det u w u = 0 := by unfold det; ring
  have hc : (∑ k, p.C k) ≠ 0 := p.pos.ne'
  refine ⟨?_,?_,?_⟩
  · simp [lift,twoplane,A,B,C,p.basis,f]
  · simp [lift,twoplane,A,B,C,h,f,g]
  · simp only [lift,Pi.add_apply, Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,div_mul_cancel₀ _ hc]
    ring

def restrict : rowSpace v →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun u := (u.val p.i,u.val p.j,∑ k, u.val k)
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum]

theorem lift_unique (r : ι → ℝ) (hr : r ∈ rowSpace v) :
    p.lift (r p.i) (r p.j) (∑ k, r k) = r := by
  have sur : Function.Surjective p.restrict := by
    rintro ⟨a,b,c⟩
    obtain ⟨h₁,h₂,h₃⟩ := p.lift_coords a b c
    exact ⟨⟨_,p.lift_row a b c⟩,Prod.ext h₁ (Prod.ext h₂ h₃)⟩
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := p.restrict) (by simp [p.dim,Module.finrank_prod])).mpr sur
  obtain ⟨h₁,h₂,h₃⟩ := p.lift_coords (r p.i) (r p.j) (∑ k, r k)
  exact congrArg Subtype.val (inj (a₁ := ⟨_, p.lift_row _ _ _⟩) (a₂ := ⟨r,hr⟩)
    (Prod.ext h₁ (Prod.ext h₂ h₃)))

abbrev U := UnitAddCircle

def axis (u : Vec) (a : U) : T := ![u.1 • a, u.2.1 • a, u.2.2 • a]

def lin (q r : Vec) : T →+ U where
  toFun a := (q.2.1*r.2.2-q.2.2*r.2.1) • a 0 -
    (q.1*r.2.2-q.2.2*r.1) • a 1 + (q.1*r.2.1-q.2.1*r.1) • a 2
  map_zero' := by simp
  map_add' := by intro a b; simp [smul_add]; abel

theorem lin_axis (q r u : Vec) (a : U) : lin q r (axis u a) = det u q r • a := by
  simp [lin,axis,det]; module

def L := lin (v p.j) p.w
def M := lin p.w (v p.i)
def N := lin (v p.i) (v p.j)
@[simp] theorem lax (a : U) : p.L (axis (v p.i) a) = a := by simp [L,lin_axis,p.basis]
@[simp] theorem may (a : U) : p.M (axis (v p.j) a) = a := by
  have h : det (v p.j) p.w (v p.i) = 1 := by rw [← p.basis]; unfold det; ring
  simp [M,lin_axis,h]
@[simp] theorem naz (a : U) : p.N (axis p.w a) = a := by
  have h : det p.w (v p.i) (v p.j) = 1 := by rw [← p.basis]; unfold det; ring
  simp [N,lin_axis,h]
@[simp] theorem lay (a : U) : p.L (axis (v p.j) a) = 0 := by
  rw [L,lin_axis,show det (v p.j) (v p.j) p.w = 0 by unfold det; ring,zero_smul]
@[simp] theorem laz (a : U) : p.L (axis p.w a) = 0 := by
  rw [L,lin_axis,show det p.w (v p.j) p.w = 0 by unfold det; ring,zero_smul]
@[simp] theorem maxis (a : U) : p.M (axis (v p.i) a) = 0 := by
  rw [M,lin_axis,show det (v p.i) p.w (v p.i) = 0 by unfold det; ring,zero_smul]
@[simp] theorem maz (a : U) : p.M (axis p.w a) = 0 := by
  rw [M,lin_axis,show det p.w p.w (v p.i) = 0 by unfold det; ring,zero_smul]
@[simp] theorem nax (a : U) : p.N (axis (v p.i) a) = 0 := by
  rw [N,lin_axis,show det (v p.i) (v p.i) (v p.j) = 0 by unfold det; ring,zero_smul]
@[simp] theorem nay (a : U) : p.N (axis (v p.j) a) = 0 := by
  rw [N,lin_axis,show det (v p.j) (v p.i) (v p.j) = 0 by unfold det; ring,zero_smul]

set_option maxHeartbeats 800000 in
theorem decomp (a : T) :
    axis (v p.i) (p.L a) + axis (v p.j) (p.M a) + axis p.w (p.N a) = a := by
  suffices h : axis (v p.i) (p.L a) + axis (v p.j) (p.M a) + axis p.w (p.N a) =
      det (v p.i) (v p.j) p.w • a by simpa [p.basis] using h
  funext k
  fin_cases k <;> simp [L,M,N,axis,lin,det] <;> module

def exp (a : U) := (AddCircle.toCircle a : ℂ)

@[simp] theorem exp_zero : exp 0 = 1 := by simp [exp]
@[simp] theorem exp_norm (a : U) : ‖exp a‖ = 1 := Circle.norm_coe _
theorem exp_add (a b : U) : exp (a+b) = exp a * exp b := by simp [exp,AddCircle.toCircle_add]
theorem exp_inj : Function.Injective exp :=
  fun _ _ h => AddCircle.injective_toCircle one_ne_zero (Circle.ext h)

def angle (z : ℂ) : U :=
  (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp z.arg)

theorem phase_eq (z : ℂ) : (‖z‖ : ℂ) * exp (angle z) = z := by
  simp only [exp,angle, ← AddCircle.homeomorphCircle_apply one_ne_zero,
    Homeomorph.apply_symm_apply,Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I _

theorem angle_mul (a : U) (z : ℂ) (hz : z ≠ 0) : angle (exp a * z) = a + angle z := by
  apply exp_inj
  apply mul_left_cancel₀ (show (‖z‖ : ℂ) ≠ 0 by simpa using hz)
  have h := phase_eq (exp a * z)
  rw [norm_mul, exp_norm, one_mul] at h
  rw [h,exp_add, mul_left_comm,phase_eq]

open scoped Classical
def onlyAt (k : ι) (a : U) : Phase ι := fun l => if k = l then a else 0

theorem beta_only (k : ι) (a : U) :
    β v (onlyAt k a) = axis (v k) a := by
  funext l
  fin_cases l <;> simp [β,onlyAt,axis,rays,smul_ite]

def patch : Set (shell v) := {x | ∀ k, k ≠ p.i → k ≠ p.j → x.val k ≠ 0}

def rel (x : ι → ℂ) : Phase ι := fun k =>
  if k = p.i ∨ k = p.j then 0 else angle (x k)

theorem rel_rotate (x : shell v) (hx : x ∈ p.patch) (a : Phase ι) :
    p.rel (rotate v a x).val =
    p.rel x.val + a - onlyAt p.i (a p.i) - onlyAt p.j (a p.j) := by
  funext k
  by_cases hi : k = p.i
  · subst k; simp [rel,onlyAt,p.ne.symm]
  by_cases hj : k = p.j
  · subst k; simp [rel,onlyAt,p.ne]
  simp [rel,onlyAt,hi,hj,Ne.symm hi,Ne.symm hj,rotate,add_comm]
  exact angle_mul _ _ (hx k hi hj)

abbrev Model := ℂ × ℂ × U
def project (x : ι → ℂ) : Model :=
  let t := β v (p.rel x)
  (exp (p.L t) * x p.i, exp (p.M t) * x p.j,p.N t)

theorem project_rotate (x : shell v) (hx : x ∈ p.patch) (a : Phase ι) :
    p.project (rotate v a x).val =
    (exp (p.L (β v a)) * (p.project x.val).1, exp (p.M (β v a)) * (p.project x.val).2.1,
      p.N (β v a) + (p.project x.val).2.2) := by
  have h (a b c : U) (z : ℂ) : exp (a+b-c) * (exp c * z) = exp b * (exp a * z) := by
    rw [← mul_assoc, ← exp_add, sub_add_cancel,add_comm,exp_add,mul_assoc]
  simp only [project, p.rel_rotate x hx,map_add,map_sub,beta_only,p.lax,p.may,p.nax,
    p.nay,p.lay,p.maxis,sub_zero]
  exact Prod.ext (h _ _ _ _) (Prod.ext (h _ _ _ _) (add_comm _ _))

theorem patch_rotate (x : shell v) (hx : x ∈ p.patch) (a : Phase ι) :
    rotate v a x ∈ p.patch := fun k hi hj => mul_ne_zero (Circle.coe_ne_zero _) (hx k hi hj)

def rad (y : Model) := p.lift (‖y.1‖^2) (‖y.2.1‖^2) 1
def target := {y : Model | ∀ k, k ≠ p.i → k ≠ p.j → 0 < p.rad y k}

theorem rad_project (x : shell v) : p.rad (p.project x.val) = squared x.val := by
  have h := p.lift_unique (squared x.val) x.property.2
  rw [x.property.1.2] at h
  simpa [rad,project,squared] using h

theorem admissible (x : shell v) (hx : x ∈ p.patch) : p.project x.val ∈ p.target := by
  intro k hi hj
  rw [p.rad_project]
  exact pow_pos (norm_pos_iff.mpr (hx k hi hj)) _

def stub (y : Model) : ι → ℂ := fun k =>
  if p.i = k then y.1 else if p.j = k then y.2.1 else (Real.sqrt (p.rad y k) : ℂ)

theorem stub_shell (y : Model) (hy : y ∈ p.target) : p.stub y ∈ shell v := by
  obtain ⟨h₁,h₂,h₃⟩ := p.lift_coords (‖y.1‖ ^ 2) (‖y.2.1‖ ^ 2) 1
  have e : squared (p.stub y) = p.rad y := by
    funext k
    by_cases hi : p.i = k
    · subst k; simp [squared,stub,rad,h₁]
    by_cases hj : p.j = k
    · subst k; simp [squared,stub,rad,h₂,p.ne]
    simp [squared,stub,hi,hj,Real.sq_sqrt (hy k (Ne.symm hi) (Ne.symm hj)).le]
  exact ⟨⟨fun k => sq_nonneg _,by rw [e]; exact h₃⟩,by rw [e]; exact p.lift_row _ _ _⟩

def base (y : Model) (hy : y ∈ p.target) : shell v := ⟨p.stub y,p.stub_shell y hy⟩

theorem base_patch (y : Model) (hy : y ∈ p.target) : p.base y hy ∈ p.patch := by
  intro k hi hj
  have h := Real.sqrt_pos.mpr (hy k hi hj)
  simp [base,stub,Ne.symm hi, Ne.symm hj,h.ne']

theorem angle_pos (r : ℝ) (h : 0 < r) : angle (r : ℂ) = 0 := by
  apply exp_inj
  have a := phase_eq (r : ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h] at a
  rw [exp_zero]
  exact mul_left_cancel₀ (show (r:ℂ) ≠ 0 by simpa using h.ne') (by rwa [mul_one])

theorem project_stub (y : Model) (hy : y ∈ p.target) :
    p.project (p.stub y) = (y.1,y.2.1,0) := by
  have h : p.rel (p.stub y) = 0 := by
    funext k
    by_cases h : k = p.i ∨ k = p.j
    · simp [rel,h]
    obtain ⟨hi,hj⟩ := not_or.mp h
    simp [rel,h,stub,Ne.symm hi,Ne.symm hj,angle_pos _ (Real.sqrt_pos.mpr (hy k hi hj))]
  simp [project,h,stub,p.ne]

theorem project_inject (s : Splitting v) (y : Model) (hy : y ∈ p.target) :
    p.project (rotate v (s.lift (axis p.w y.2.2)) (p.base y hy)).val = y := by
  rw [p.project_rotate _ (p.base_patch y hy),s.proj]
  have h : p.project (p.base y hy).val = _ := p.project_stub y hy
  simp [h]

def correction (x : ι → ℂ) :=
  p.rel x - onlyAt p.i (p.L (β v (p.rel x))) - onlyAt p.j (p.M (β v (p.rel x)))

theorem correction_beta (x : ι → ℂ) :
    β v (p.correction x) = axis p.w (p.project x).2.2 := by
  simp only [correction, map_sub,beta_only,project]
  have h := p.decomp (β v (p.rel x))
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add]
  exact h.symm.trans (by abel)

theorem restore (x : shell v) (hx : x ∈ p.patch) :
    rotate v (p.correction x.val) (p.base _ (p.admissible x hx)) = x := by
  apply Subtype.ext
  funext k
  have h (a : U) (z : ℂ) : exp (-a) * (exp a * z) = z := by
    rw [← mul_assoc, ← exp_add, neg_add_cancel,exp_zero,one_mul]
  change exp (p.correction x.val k) * p.stub (p.project x.val) k = x.val k
  by_cases hi : k = p.i
  · subst k; simp [correction,onlyAt,p.ne.symm,stub,rel,project,h]
  by_cases hj : k = p.j
  · subst k; simp [correction,onlyAt,p.ne,stub,rel,project,h]
  simp [correction,onlyAt,Ne.symm hi,Ne.symm hj,stub,rel,hi,hj,p.rad_project,squared,
    Real.sqrt_sq (norm_nonneg _),mul_comm,phase_eq]

theorem restore_link (s : Splitting v) (x : shell v) (hx : x ∈ p.patch) :
    π v (rotate v (s.lift (axis p.w (p.project x.val).2.2))
      (p.base _ (p.admissible x hx))) = π v x := by
  rw [← shift_mk, shift_eq v ((s.proj _).trans (p.correction_beta x.val).symm),
    shift_mk, p.restore x hx]

def source := π v '' p.patch
def read (q : Link v) := p.project q.out.val
def write (s : Splitting v) (d : Link v) (y : Model) : Link v :=
  if h : y ∈ p.target then π v (rotate v (s.lift (axis p.w y.2.2)) (p.base y h)) else d

theorem read_mk (x : shell v) (hx : x ∈ p.patch) :
    p.read (π v x) = p.project x.val := by
  have h : π v (π v x).out = π v x := Quotient.out_eq _
  obtain ⟨a,ha⟩ := (π_eq v).mp h
  unfold read
  rw [← ha,p.project_rotate _ hx,AddMonoidHom.mem_ker.mp a.property]
  simp

theorem source_mk (x : shell v) : π v x ∈ p.source ↔ x ∈ p.patch := by
  refine ⟨?_,fun hx => ⟨_,hx,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  obtain ⟨a,ha⟩ := (π_eq v).mp e.symm
  exact ha ▸ p.patch_rotate y hy a.val

theorem open_patch : IsOpen p.patch := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  change ∀ᶠ y : shell v in nhds x, ∀ k, k ≠ p.i → k ≠ p.j → y.val k ≠ 0
  refine Filter.eventually_all.mpr fun k => ?_
  by_cases h : k = p.i ∨ k = p.j
  · exact Filter.Eventually.of_forall (fun y hi hj => False.elim (h.elim hi hj))
  obtain ⟨hi,hj⟩ := not_or.mp h
  exact (((continuous_apply k).comp continuous_subtype_val).continuousAt.eventually_ne
    (hx k hi hj)).mono fun _ h _ _ => h

theorem open_source : IsOpen p.source := (π_open v).isOpenMap _ p.open_patch

theorem smooth_rad (k : ι) : ContDiff ℝ ∞
    (fun y : ℂ × ℂ => p.lift (‖y.1‖ ^ 2) (‖y.2‖ ^ 2) 1 k) := by
  have h₁ : ContDiff ℝ ∞ (fun y : ℂ × ℂ => ‖y.1‖ ^ 2) := contDiff_fst.norm_sq ℝ
  have h₂ : ContDiff ℝ ∞ (fun y : ℂ × ℂ => ‖y.2‖ ^ 2) := contDiff_snd.norm_sq ℝ
  simp only [lift,twoplane,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  fun_prop

theorem cont_rad (k : ι) : Continuous (fun y : Model => p.rad y k) := by
  simp only [rad,lift,twoplane,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  fun_prop

theorem open_target : IsOpen p.target := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  change ∀ᶠ y : Model in nhds x, ∀ k, k ≠ p.i → k ≠ p.j → 0 < p.rad y k
  refine Filter.eventually_all.mpr fun k => ?_
  by_cases h : k = p.i ∨ k = p.j
  · exact Filter.Eventually.of_forall (fun y hi hj => False.elim (h.elim hi hj))
  obtain ⟨hi,hj⟩ := not_or.mp h
  exact ((p.cont_rad k).continuousAt.eventually
    (lt_mem_nhds (hx k hi hj))).mono fun _ h _ _ => h

theorem angle_cont (z : ℂ) (hz : z ≠ 0) : ContinuousAt angle z := by
  have h : ContinuousAt (fun y : ℂ => y / (‖y‖ : ℂ)) z := by
    apply ContinuousAt.div
    · exact continuousAt_id
    · fun_prop
    · simpa using hz
  apply (AddCircle.homeomorphCircle one_ne_zero).isEmbedding.continuousAt_iff.mpr
  apply Topology.IsEmbedding.subtypeVal.continuousAt_iff.mpr
  apply h.congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne hz] with y hy
  change (↑(AddCircle.homeomorphCircle one_ne_zero (angle y)) : ℂ) = y / (‖y‖ : ℂ)
  rw [AddCircle.homeomorphCircle_apply]
  change exp (angle y) = _
  apply (eq_div_iff (by simpa using hy : (‖y‖ : ℂ) ≠ 0)).mpr
  rw [mul_comm,phase_eq]

theorem lin_cont (q r : Vec) : Continuous (lin q r) := by
  simp only [lin, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  fun_prop

theorem exp_cont : Continuous exp :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

theorem project_cont (x : shell v) (hx : x ∈ p.patch) :
    ContinuousAt (fun y : shell v => p.project y.val) x := by
  have hc : ContinuousAt (fun y : shell v => p.rel y.val) x := by
    apply continuousAt_pi.mpr
    intro k
    by_cases h : k = p.i ∨ k = p.j
    · simp only [rel,h, ite_true]; exact continuousAt_const
    obtain ⟨hi,hj⟩ := not_or.mp h
    simp only [rel,h, ite_false]
    exact ContinuousAt.comp (f := fun y : shell v => y.val k)
      (angle_cont _ (hx k hi hj)) ((continuous_apply k).comp continuous_subtype_val).continuousAt
  have ht := (β_cont v).continuousAt.comp hc
  exact ((exp_cont.continuousAt.comp ((lin_cont _ _).continuousAt.comp ht)).mul
    ((continuous_apply p.i).comp continuous_subtype_val).continuousAt).prodMk_nhds
    (((exp_cont.continuousAt.comp ((lin_cont _ _).continuousAt.comp ht)).mul
      ((continuous_apply p.j).comp continuous_subtype_val).continuousAt).prodMk_nhds
        ((lin_cont _ _).continuousAt.comp ht))

theorem read_cont : ContinuousOn p.read p.source := by
  rintro _ ⟨x,hx,rfl⟩
  apply ContinuousAt.continuousWithinAt
  apply (π_open v).continuousAt_comp_iff.mp
  exact (p.project_cont x hx).congr_of_eventuallyEq
    ((p.open_patch.eventually_mem hx).mono fun y hy => p.read_mk y hy)

theorem stub_cont : Continuous p.stub := by
  apply continuous_pi
  intro k
  unfold stub
  by_cases hi : p.i = k
  · simp only [hi,ite_true]; fun_prop
  by_cases hj : p.j = k
  · simp only [hi,hj,ite_false,ite_true]; fun_prop
  simp only [hi,hj,ite_false]
  exact Complex.continuous_ofReal.comp (p.cont_rad k).sqrt

theorem axis_cont (w : Vec) : Continuous (axis w) := by
  apply continuous_pi
  intro k
  fin_cases k <;> simp [axis] <;> fun_prop

theorem write_cont (s : Splitting v) (d : Link v) : ContinuousOn (p.write s d) p.target := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : Continuous (fun y : p.target => p.base y.val y.property) :=
    (p.stub_cont.comp continuous_subtype_val).subtype_mk _
  have e : p.target.domRestrict (p.write s d) =
      fun y : p.target => π v (rotate v (s.lift (axis p.w y.val.2.2))
        (p.base y.val y.property)) := funext fun y => dite_eq_left y.property
  rw [e]
  exact (π_open v).continuous.comp ((rotate_cont v).comp
    ((s.cont.comp ((axis_cont p.w).comp
      (show Continuous (fun y : p.target => y.val.2.2) by fun_prop))).prodMk h))

def chart (s : Splitting v) (d : Link v) : OpenPartialHomeomorph (Link v) Model where
  toFun := p.read
  invFun := p.write s d
  source := p.source
  target := p.target
  map_source' := by
    rintro _ ⟨x,hx,rfl⟩
    rw [p.read_mk _ hx]; exact p.admissible _ hx
  map_target' := by
    intro y hy
    rw [write,dite_eq_left hy,p.source_mk]
    exact p.patch_rotate _ (p.base_patch y hy) _
  left_inv' := by
    rintro _ ⟨x,hx,rfl⟩
    rw [p.read_mk _ hx,write,dite_eq_left (p.admissible _ hx)]
    exact p.restore_link s x hx
  right_inv' := by
    intro y hy
    rw [write,dite_eq_left hy,p.read_mk _ (p.patch_rotate _ (p.base_patch y hy) _)]
    exact p.project_inject s y hy
  open_source := p.open_source
  open_target := p.open_target
  continuousOn_toFun := p.read_cont
  continuousOn_invFun := p.write_cont s d

theorem coverage (next : ι → ι) (hg : GoodCone.good v next) (f : ι → Patch v)
    (hi : ∀ k, (f k).i = k) (hj : ∀ k, (f k).j = next k)
    (s : Splitting v) (d : Link v) :
    ∃ p : Patch v, d ∈ (p.chart s d).source := by
  obtain ⟨x,hx⟩ := (π_open v).surjective d
  obtain ⟨i,h⟩ := shell_support v next hg x
  refine ⟨f i,x,?_,hx⟩
  intro k hk hl hzero
  rw [hi] at hk
  rw [hj] at hl
  exact (h k hzero).elim hk hl

namespace Pentagon
open PentagonToric
set_option maxHeartbeats 800000 in
def canon (i : Fin 5) : Patch ray where
  i := i
  j := nextIndex i
  w := completion i
  ne := (show ∀ i, i ≠ nextIndex i by decide) i
  basis := adjacent_basis_det i
  pos := by fin_cases i <;> norm_num [Fin.sum_univ_succ, nextIndex,ray,det]
  dim := Reduction.Pentagon.row_dims

theorem covered (d : Link ray) :
    ∃ p : Patch ray, d ∈ (p.chart pentagon d).source :=
  coverage nextIndex GoodCone.Pentagon.all_faces canon (fun _ => rfl) (fun _ => rfl)
    pentagon d
end Pentagon

namespace Hexagon
open HexagonToric
set_option maxHeartbeats 800000 in
def canon (i : Fin 6) : Patch ray where
  i := i
  j := nextIndex i
  w := completion i
  ne := (show ∀ i, i ≠ nextIndex i by decide) i
  basis := adjacent_basis_det i
  pos := by fin_cases i <;> norm_num [Fin.sum_univ_succ, nextIndex,ray,det]
  dim := Reduction.Hexagon.row_dims

theorem covered (d : Link ray) :
    ∃ p : Patch ray, d ∈ (p.chart hexagon d).source :=
  coverage nextIndex GoodCone.Hexagon.all_faces canon (fun _ => rfl) (fun _ => rfl)
    hexagon d
end Hexagon

end Patch
end PolarVolumes.Reduction
