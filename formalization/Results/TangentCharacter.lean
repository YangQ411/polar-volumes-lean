import Results.Fields
import Results.Apex
import Results.AffineCone

noncomputable section
namespace PolarVolumes.Toric
open AddMonoidAlgebra
open PentagonToric (Vec)
variable {A : Type} [AddCancelCommMonoid A]

def tangentCharacter (m : A) (hp : ∀ a b : A, a+b = 0 → a = 0 ∧ b = 0)
    (hm : ∀ a b : A, a+b = m → a = 0 ∨ b = 0) :
    Multiplicative A →* DualNumber ℂ := by
  classical
  refine ⟨⟨fun x => if x.toAdd = 0 then 1 else
    if x.toAdd = m then DualNumber.eps else 0,by simp⟩,?_⟩
  intro a b
  by_cases ha : a.toAdd = 0
  · simp [ha]
  by_cases hb : b.toAdd = 0
  · simp [hb]
  have h0 : a.toAdd + b.toAdd ≠ 0 := fun e => ha (hp _ _ e).1
  have h1 : a.toAdd + b.toAdd ≠ m := fun e => (hm _ _ e).elim ha hb
  simp only [show (a*b).toAdd = a.toAdd + b.toAdd from rfl,
    ite_eq_right ha,ite_eq_right hb,ite_eq_right h0,ite_eq_right h1]
  split_ifs <;> simp

def tangent (m : A) (hp : ∀ a b : A, a+b = 0 → a = 0 ∧ b = 0)
    (hm : ∀ a b : A, a+b = m → a = 0 ∨ b = 0) :=
  AddMonoidAlgebra.lift ℂ (DualNumber ℂ) A (tangentCharacter m hp hm)

theorem tangent_fst (m : A) (hp : ∀ a b : A, a+b = 0 → a = 0 ∧ b = 0)
    (hm : ∀ a b : A, a+b = m → a = 0 ∨ b = 0) (x : AddMonoidAlgebra ℂ A) :
    (tangent m hp hm x).fst = apexEvaluation hp x := by
  classical
  induction x using AddMonoidAlgebra.induction_on with
  | of a =>
    change (tangent m hp hm (single a 1)).fst = apexEvaluation hp (single a 1)
    rw [tangent,lift_single,apex_single]
    by_cases he : a = 0
    · simp [tangentCharacter,he]
    · simp [tangentCharacter,he]
      split_ifs <;> simp
  | add x y hx hy => simp [hx,hy]
  | smul c x hx => simp [hx]

def Obstruction (I : Ideal (AddMonoidAlgebra ℂ A)) : Prop :=
  ∃ (F : AddMonoidAlgebra ℂ A →ₐ[ℂ] DualNumber ℂ) (m p q : AddMonoidAlgebra ℂ A),
    (∀ z ∉ I, (F z).fst ≠ 0) ∧ F m = DualNumber.eps ∧ F p = 0 ∧ F q = 0 ∧ m^3 = p*q

theorem obstruction_of_atom (m p q : A) (hp : ∀ a b : A, a+b = 0 → a = 0 ∧ b = 0)
    (hm : ∀ a b : A, a+b = m → a = 0 ∨ b = 0)
    (h₀ : m ≠ 0) (h₁ : p ≠ 0) (h₂ : q ≠ 0) (h₃ : p ≠ m) (h₄ : q ≠ m)
    (hr : m+m+m = p+q) : Obstruction (monomialApex hp).asIdeal := by
  classical
  refine ⟨tangent m hp hm,single m 1,single p 1,single q 1,?_,?_,?_,?_,?_⟩
  · intro z hz
    rw [tangent_fst]
    exact hz
  · simp [tangent,tangentCharacter,h₀]
  · simp [tangent,tangentCharacter,h₁,h₃]
  · simp [tangent,tangentCharacter,h₂,h₄]
  · rw [pow_succ,pow_two,single_mul_single,single_mul_single,single_mul_single,hr]
    simp

variable {ι : Type} (v : ι → Vec)
def narrow : Prop := ∀ a : Vec, (∀ i, 0 ≤ ev (v i) a ∧ ev (v i) a ≤ 1) →
  a = 0 ∨ a = (0,0,1)

theorem obstruction_diagram (hp : ∀ a b : lattice v, a+b = 0 → a = 0 ∧ b = 0)
    (h : narrow v) (ht : ∀ i, (v i).2.2 = 1) (hb : ∀ i, 0 ≤ (v i).1 ∧ (v i).1 ≤ 3) :
    Obstruction (monomialApex hp).asIdeal := by
  let m : lattice v := ⟨(0,0,1),fun i => by simp [ev,ht]⟩
  let p : lattice v := ⟨(1,0,0),fun i => by simpa [ev] using (hb i).1⟩
  let q : lattice v := ⟨(-1,0,3),fun i => by simp [ev,ht]; linarith [(hb i).2]⟩
  apply obstruction_of_atom m p q hp
  · intro a b he
    have ha (i : ι) : ev (v i) a.val ≤ 1 := by
      have e := congrArg (ev (v i)) (show a.val + b.val = m.val from congrArg Subtype.val he)
      rw [ev_add, show ev (v i) m.val = 1 by simp [ev,m,ht]] at e
      linarith [b.property i]
    rcases h a.val (fun i => ⟨a.property i,ha i⟩) with e | e
    · exact Or.inl (Subtype.ext e)
    · have he' : a = m := Subtype.ext e
      rw [he'] at he
      exact Or.inr (add_left_cancel (he.trans (add_zero m).symm))
  · exact fun e => (by decide : ((0,0,1) : Vec) ≠ 0) (congrArg Subtype.val e)
  · exact fun e => (by decide : ((1,0,0) : Vec) ≠ 0) (congrArg Subtype.val e)
  · exact fun e => (by decide : ((-1,0,3) : Vec) ≠ 0) (congrArg Subtype.val e)
  · exact fun e => (by decide : ((1,0,0) : Vec) ≠ (0,0,1)) (congrArg Subtype.val e)
  · exact fun e => (by decide : ((-1,0,3) : Vec) ≠ (0,0,1)) (congrArg Subtype.val e)
  · apply Subtype.ext
    change ((0,0,1) : Vec)+(0,0,1)+(0,0,1) = (1,0,0)+(-1,0,3)
    decide

open PentagonToric in
theorem obstructionP : Obstruction pentagonApex.asIdeal := by
  apply obstruction_diagram ray _ _ height_one (by decide)
  rintro ⟨x,y,z⟩ h
  have a := h 0
  have b := h 2
  have c := h 3
  norm_num [ev,ray] at a b c
  change (x,y,z) = (0,0,0) ∨ (x,y,z) = (0,0,1)
  simp only [Prod.mk.injEq]
  omega

open HexagonToric in
theorem obstructionH : Obstruction hexagonApex.asIdeal := by
  apply obstruction_diagram ray _ _ height_one (by decide)
  rintro ⟨x,y,z⟩ h
  have a := h 0
  have b := h 2
  have c := h 3
  have d := h 5
  norm_num [ev,ray] at a b c d
  change (x,y,z) = (0,0,0) ∨ (x,y,z) = (0,0,1)
  simp only [Prod.mk.injEq]
  omega

end PolarVolumes.Toric
