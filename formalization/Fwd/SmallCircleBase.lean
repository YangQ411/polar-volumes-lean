import Fwd.SmallCover
import QChart
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open CategoryTheory Limits AlgebraicTopology P2Q P2T
noncomputable section
namespace Fwd.SmallCircle
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem hom {f g : C(X,Y)} (n : ℕ) (h : f.Homotopy g) :
    push n f = push n g :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) h (ModuleCat.of ℚ ℚ) n

def hIso (n : ℕ) (f : C(X,Y)) (g : C(Y,X))
    (hf : (g.comp f).Homotopy (ContinuousMap.id X))
    (hg : (f.comp g).Homotopy (ContinuousMap.id Y)) : H n X ≃ₗ[ℚ] H n Y :=
  let e : H n X ≅ H n Y :=
    { hom := push n f
      inv := push n g
      hom_inv_id := by rw [← compose,hom n hf,unitMap]
      inv_hom_id := by rw [← compose,hom n hg,unitMap] }
  e.toLinearEquiv

abbrev R := ModuleCat.of ℚ ℚ
abbrev V := ModuleCat.of ℚ (ℚ × ℚ)
abbrev family := fun _ : Bool => R
def side : Bool → (R ⟶ V)
  | false => ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)
  | true => ModuleCat.ofHom (LinearMap.inr ℚ ℚ ℚ)
def collect : V ⟶ ∐ family :=
  ModuleCat.ofHom ((Sigma.ι family false).hom.coprod (Sigma.ι family true).hom)

def combine : (∐ family) ≅ V where
  hom := Sigma.desc side
  inv := collect
  hom_inv_id := by
    apply Sigma.hom_ext
    intro b
    rw [Sigma.ι_comp_desc_assoc,Category.comp_id]
    cases b
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (Sigma.ι family false).hom x + (Sigma.ι family true).hom 0 = _
      simp
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (Sigma.ι family false).hom 0 + (Sigma.ι family true).hom x = _
      simp
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change (Sigma.desc side).hom ((Sigma.ι family false).hom x + (Sigma.ι family true).hom y) = _
    rw [map_add]
    change (Sigma.ι family false ≫ Sigma.desc side).hom x +
       (Sigma.ι family true ≫ Sigma.desc side).hom y = (x,y)
    rw [Sigma.ι_comp_desc,Sigma.ι_comp_desc]
    change (x,(0:ℚ)) + ((0:ℚ),y) = _
    simp

def two : H 0 Bool ≃ₗ[ℚ] (ℚ × ℚ) :=
  ((singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} ℚ)
    R (TopCat.of Bool)) ≪≫ combine).toLinearEquiv
def one : H 0 Unit ≃ₗ[ℚ] ℚ :=
  (asIso ((TopCat.of Unit).singularHomology₀ε R)).toLinearEquiv

theorem contracted {n : ℕ} (hn : n ≠ 0) {p : X}
    (f : (ContinuousMap.const X p).Homotopy (ContinuousMap.id X)) :
    Subsingleton (H n X) := by
  have h := hom n f
  rw [constMap hn,unitMap] at h
  exact ModuleCat.isZero_iff_subsingleton.mp ((Limits.IsZero.iff_id_eq_zero _).mpr h.symm)

theorem signedRank {Z : Type} [TopologicalSpace Z] (z : Z) (a : X) (b : Y) :
    Module.finrank ℚ (LinearMap.range (P2T.signed 0 (ContinuousMap.const Z a) (ContinuousMap.const Z b))) = 1 := by
  let g := P2T.signed 0 (ContinuousMap.const Unit a) (ContinuousMap.const Unit b)
  let f := (push 0 (ContinuousMap.const Z ())).hom
  have hg : Function.Injective g := by
    apply Function.LeftInverse.injective (g := fun x => (push 0 (ContinuousMap.const X ())).hom x.1)
    intro x
    change (push 0 (ContinuousMap.const Unit a) ≫ push 0 (ContinuousMap.const X ())).hom x = x
    rw [← compose]
    change (push 0 (ContinuousMap.id Unit)).hom x = x
    rw [unitMap]
    rfl
  have hf : Function.Surjective f := by
    intro x
    refine ⟨(push 0 (ContinuousMap.const Unit z)).hom x,?_⟩
    change (push 0 (ContinuousMap.const Unit z) ≫ push 0 (ContinuousMap.const Z ())).hom x = x
    rw [← compose]
    change (push 0 (ContinuousMap.id Unit)).hom x = x
    rw [unitMap]
    rfl
  have eq : P2T.signed 0 (ContinuousMap.const Z a) (ContinuousMap.const Z b) = g.comp f := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change _ = (push 0 (ContinuousMap.const Z ()) ≫ push 0 (ContinuousMap.const Unit a)).hom x
      rw [← compose]
      rfl
    · change _ = -((push 0 (ContinuousMap.const Z ()) ≫ push 0 (ContinuousMap.const Unit b)).hom x)
      rw [← compose]
      rfl
  rw [eq,LinearMap.range_comp_of_range_eq_top g (LinearMap.range_eq_top.mpr hf),
    LinearMap.finrank_range_of_inj hg,one.finrank_eq,Module.finrank_self]

def cut (a : ℝ) : Set ℂ := {z | 0 < a * z.re ∨ z.im ≠ 0}

theorem op (a : ℝ) : IsOpen (cut a) := by
  change IsOpen ({z : ℂ | 0 < a * z.re} ∪ {z : ℂ | z.im ≠ 0})
  exact (isOpen_lt (continuous_const (y := (0:ℝ))) ((continuous_const (y := a)).mul Complex.continuous_re)).union
    (isOpen_ne_fun Complex.continuous_im (continuous_const (y := (0:ℝ))))

def center (a : ℝ) (h : a ≠ 0) : cut a := ⟨(a : ℂ), Or.inl (by simpa [pow_two] using sq_pos_of_ne_zero h)⟩

def contract (a : ℝ) (h : a ≠ 0) :
    (ContinuousMap.const ↥(cut a) (center a h)).Homotopy (ContinuousMap.id ↥(cut a)) where
  toFun u := ⟨(1-u.1.val) • (a : ℂ) + u.1.val • u.2.val,by
    simp only [cut,Set.mem_ofPred_eq]
    simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    rcases u.2.property with r|r
    · left
      have hh := sq_pos_of_ne_zero h
      have hh' := u.1.property
      rcases hh'.1.eq_or_lt with ht|ht
      · rw [← ht]
        nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hh'.2) hh.le, mul_pos ht r]
    · by_cases ht : u.1.val = 0
      · left
        simpa [ht,← pow_two] using sq_pos_of_ne_zero h
      exact Or.inr (mul_ne_zero ht r)⟩
  continuous_toFun := by fun_prop
  map_zero_left := by intro z; apply Subtype.ext; simp [center]
  map_one_left := by intro z; apply Subtype.ext; simp

def overlap : Set ℂ := cut 1 ∩ cut (-1)
theorem criterion (z : ℂ) : z ∈ overlap ↔ z.im ≠ 0 := by
  constructor
  · rintro ⟨r,s⟩
    rcases r with h|h
    · rcases s with k|k
      · linarith
      exact k
    exact h
  intro h
  exact ⟨Or.inr h, Or.inr h⟩

theorem union_eq : cut 1 ∪ cut (-1) = {z : ℂ | z ≠ 0} := by
  ext z
  simp only [cut,Set.mem_union,Set.mem_ofPred_eq, one_mul,neg_mul]
  constructor
  · rintro h rfl
    simp at h
  intro h
  by_cases hz : z.im = 0
  · have hx : z.re ≠ 0 := fun e => h (Complex.ext e hz)
    rcases lt_or_gt_of_ne hx with r|r
    · exact Or.inr (Or.inl (by linarith))
    exact Or.inl (Or.inl r)
  exact Or.inl (Or.inr hz)


def sign : C(overlap,Bool) := by
  refine ⟨fun z => if 0 < z.val.im then true else false,?_⟩
  have f : Continuous (fun z : overlap => z.val.im) := Complex.continuous_im.comp continuous_subtype_val
  have c : IsClopen {z : overlap | 0 < z.val.im} := by
    refine ⟨?_,isOpen_lt continuous_const f⟩
    rw [← isOpen_compl_iff]
    have e : {z : overlap | 0 < z.val.im}ᶜ = {z : overlap | z.val.im < 0} := by
      ext z
      exact not_lt.trans ⟨fun l => lt_of_le_of_ne l ((criterion z.val).mp z.property), le_of_lt⟩
    rw [e]
    exact isOpen_lt f continuous_const
  exact Continuous.if (fun z hz => by rw [c.frontier_eq] at hz; contradiction)
    continuous_const continuous_const

def reprB : C(Bool,overlap) where
  toFun b := ⟨if b then Complex.I else -Complex.I, (criterion _).mpr (by cases b <;> simp)⟩
  continuous_toFun := continuous_of_discreteTopology

def retract : (reprB.comp sign).Homotopy (ContinuousMap.id ↥overlap) where
  toFun u := ⟨(1-u.1.val) • (reprB (sign u.2)).val + u.1.val • u.2.val,by
    apply (criterion _).mpr
    simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
    have ht := u.1.property
    have hz := (criterion _).mp u.2.property
    by_cases h : 0 < u.2.val.im
    · have e : (reprB (sign u.2)).val.im = 1 := by simp [reprB,sign,h]
      rw [e]
      apply ne_of_gt
      rcases ht.1.eq_or_lt with k|k
      · rw [← k]; norm_num
      nlinarith [mul_pos k h,ht.2]
    · have e : (reprB (sign u.2)).val.im = -1 := by simp [reprB,sign,h]
      rw [e]
      apply ne_of_lt
      rcases ht.1.eq_or_lt with k|k
      · rw [← k]; norm_num
      nlinarith [mul_neg_of_pos_of_neg k (lt_of_le_of_ne (le_of_not_gt h) hz),ht.2]⟩
  continuous_toFun := by fun_prop
  map_zero_left := by intro x; apply Subtype.ext; simp
  map_one_left := by intro x; apply Subtype.ext; simp
def retractIso (n : ℕ) : H n ↥overlap ≃ₗ[ℚ] H n Bool :=
  hIso n sign reprB retract (by
    have e : sign.comp reprB = ContinuousMap.id Bool := by
      ext b
      cases b <;> simp [reprB,sign]
    rw [e]
    exact .refl _)
#check hom
#print axioms hom
#check hIso
#print axioms hIso
#check R
#print axioms R
#check V
#print axioms V
#check family
#print axioms family
#check side
#print axioms side
#check collect
#print axioms collect
#check combine
#print axioms combine
#check two
#print axioms two
#check one
#print axioms one
#check contracted
#print axioms contracted
#check signedRank
#print axioms signedRank
#check cut
#print axioms cut
#check op
#print axioms op
#check center
#print axioms center
#check contract
#print axioms contract
#check overlap
#print axioms overlap
#check criterion
#print axioms criterion
#check union_eq
#print axioms union_eq
#check sign
#print axioms sign
#check reprB
#print axioms reprB
#check retract
#print axioms retract
#check retractIso
#print axioms retractIso
end Fwd.SmallCircle
