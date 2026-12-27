import Results.Diagram

noncomputable section
namespace PolarVolumes.Toric
open PentagonToric (Vec det)
open GoodCone

def ev (p m : Vec) := p.1*m.1 + p.2.1*m.2.1 + p.2.2*m.2.2

@[simp] theorem ev_add (p a b : Vec) : ev p (a+b) = ev p a + ev p b := by simp [ev]; ring
@[simp] theorem ev_sub (p a b : Vec) : ev p (a-b) = ev p a - ev p b := by simp [ev]; ring
@[simp] theorem ev_nat (p a : Vec) (n : ℕ) : ev p (n • a) = n * ev p a := by simp [ev]; ring
@[simp] theorem ev_z (p a : Vec) (n : ℤ) : ev p (n • a) = n * ev p a := by simp [ev]; ring
def cross (p q : Vec) : Vec :=
  (p.2.1*q.2.2-p.2.2*q.2.1,p.2.2*q.1-p.1*q.2.2,p.1*q.2.1-p.2.1*q.1)

theorem ev_cross (p q r : Vec) : ev r (cross p q) = det p q r := by unfold ev cross det; ring
theorem ev_left (p q : Vec) : ev p (cross p q) = 0 := by unfold ev cross; ring
theorem ev_right (p q : Vec) : ev q (cross p q) = 0 := by unfold ev cross; ring
theorem cyclic_det (p q r : Vec) : det p q r = det q r p := by unfold det; ring

def expand (p q r m : Vec) := m.1 • cross q r + m.2.1 • cross r p + m.2.2 • cross p q

theorem reconstruct (p q r : Vec) (h : det p q r = 1) (a : Vec) :
    expand p q r (ev p a,ev q a,ev r a) = a := by
  have e : expand p q r (ev p a,ev q a,ev r a) = det p q r • a := by
    apply Prod.ext
    · simp [expand,cross,det,ev]; ring
    · apply Prod.ext <;> simp [expand,cross,det,ev] <;> ring
  rw [e,h,one_smul]

theorem coordinates (p q r : Vec) (h : det p q r = 1) (m : Vec) :
    (ev p (expand p q r m), ev q (expand p q r m), ev r (expand p q r m)) = m := by
  have h' : det q r p = 1 := by rw [← cyclic_det,h]
  have h'' : det r p q = 1 := by rw [← cyclic_det,h']
  simp only [expand,ev_add,ev_z,ev_left,ev_right,ev_cross,h,h',h'',mul_zero,mul_one,zero_add,add_zero]

variable {ι : Type} (v : ι → Vec)

def lattice : AddSubmonoid Vec where
  carrier := {m | ∀ i, 0 ≤ ev (v i) m}
  zero_mem' := fun i => by simp [ev]
  add_mem' {a b} ha hb i := by rw [ev_add]; exact add_nonneg (ha i) (hb i)

instance latticeCancel : AddCancelCommMonoid (lattice v) :=
  { (inferInstance : AddCommMonoid (lattice v)) with
    add_left_cancel := fun a b c he =>
      Subtype.ext (add_left_cancel (show a.val + b.val = a.val + c.val from congrArg Subtype.val he)) }

abbrev Std := ℕ × ℕ × ℤ

def localizeAt (i j : ι) (w : Vec) : lattice v →+ Std where
  toFun a := ((ev (v i) a.val).toNat,(ev (v j) a.val).toNat,ev w a.val)
  map_zero' := by simp [ev]
  map_add' a b := by
    have h₁ := a.property i
    have h₂ := b.property i
    have h₃ := a.property j
    have h₄ := b.property j
    apply Prod.ext
    · simp; omega
    · apply Prod.ext <;> simp <;> omega

theorem localizeAt_inj (i j : ι) (w : Vec) (h : det (v i) (v j) w = 1) :
    Function.Injective (localizeAt v i j w) := by
  intro a b he
  have he' (a : lattice v) :
      expand (v i) (v j) w ((localizeAt v i j w a).1,
      (localizeAt v i j w a).2.1,(localizeAt v i j w a).2.2) = a.val := by
    change expand _ _ _ (((ev (v i) a.val).toNat : ℤ),((ev (v j) a.val).toNat : ℤ),ev w a.val) = _
    rw [Int.toNat_of_nonneg (a.property i),Int.toNat_of_nonneg (a.property j)]
    exact reconstruct _ _ _ h _
  apply Subtype.ext
  exact (he' a).symm.trans (by rw [he]; exact he' b)

variable [Fintype ι]

theorem shift_nonnegative (b d : Vec) (hd : ∀ k, 0 ≤ ev (v k) d)
    (hz : ∀ k, ev (v k) d = 0 → 0 ≤ ev (v k) b) :
    ∃ n : ℕ, b + n • d ∈ lattice v := by
  let n := ∑ k, (ev (v k) b).natAbs
  refine ⟨n,fun k => ?_⟩
  rw [ev_add,ev_nat]
  by_cases h : ev (v k) d = 0
  · simpa [h] using hz k h
  have hi : (ev (v k) b).natAbs ≤ n :=
    Finset.single_le_sum (f := fun k => (ev (v k) b).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hk := hd k
  have he := mul_le_mul_of_nonneg_left (show 1 ≤ ev (v k) d by omega)
    (Nat.cast_nonneg (α := ℤ) n)
  omega

def StandardCover {ι : Type} (A : Type) [AddCancelCommMonoid A] : Prop :=
  ∃ w : ι → A, (∀ i, ∃ f : A →+ Std, Function.Injective f ∧ f (w i) = (0,0,1) ∧
    ∀ b : Std, ∃ n : ℕ, ∃ a : A, f a = b + n • f (w i)) ∧
    ∀ a : A, a ≠ 0 → ∃ i, ∃ n : ℕ, ∃ b : A, n • a = w i + b

theorem cover [DecidableEq ι] (next : ι → ι) (c : ι → Vec)
    (hd : ∀ i, det (v i) (v (next i)) (c i) = 1)
    (hp : ∀ i j, if j = i ∨ j = next i then det (v i) (v (next i)) (v j) = 0
      else 0 < det (v i) (v (next i)) (v j))
    (hg : good v next) :
    StandardCover (ι := ι) (lattice v) := by
  have hn (i j : ι) : 0 ≤ ev (v j) (cross (v i) (v (next i))) := by
    rw [ev_cross]
    have h := hp i j
    split at h <;> omega
  let w : ι → lattice v := fun i => ⟨cross (v i) (v (next i)),hn i⟩
  refine ⟨w,?_,?_⟩
  · intro i
    let f := localizeAt v i (next i) (c i)
    refine ⟨f,localizeAt_inj v _ _ _ (hd i),?_,?_⟩
    · simp [f,localizeAt,w,ev_left,ev_right,ev_cross,hd]
    · intro b
      let m : Vec := (b.1,b.2.1,b.2.2)
      let a := expand (v i) (v (next i)) (c i) m
      have hb : (ev (v i) a,ev (v (next i)) a,ev (c i) a) = m :=
        coordinates _ _ _ (hd i) _
      simp only [m,Prod.mk.injEq] at hb
      have hz (j : ι) (h : ev (v j) (w i).val = 0) : 0 ≤ ev (v j) a := by
        have h' := hp i j
        change ev (v j) (cross _ _) = 0 at h
        rw [ev_cross] at h
        split at h'
        · rename_i he
          rcases he with rfl|rfl
          · rw [hb.1]; exact Nat.cast_nonneg _
          · rw [hb.2.1]; exact Nat.cast_nonneg _
        omega
      obtain ⟨n,h⟩ := shift_nonnegative v a _ (hn i) hz
      refine ⟨n,⟨_,h⟩,?_⟩
      simp [f,localizeAt,w,ev_left,ev_right,hb.1,hb.2.1,hb.2.2,-nsmul_eq_mul]
      apply Prod.ext
      · simp
      · apply Prod.ext <;> simp
  · intro a ha
    let u : ℝ × Area.Plane := (a.val.2.2,![a.val.1,a.val.2.1])
    have he (j : ι) : form (v j) u = (ev (v j) a.val : ℝ) := by
      simp [u,form,ev]; ring
    have hu : u ∈ dual v := fun j => by rw [he]; exact_mod_cast a.property j
    have hne : u ≠ 0 := by
      intro e
      have h₁ := congrArg Prod.fst e
      have h₂ := congrFun (congrArg Prod.snd e) 0
      have h₃ := congrFun (congrArg Prod.snd e) 1
      simp [u] at h₁ h₂ h₃
      apply ha
      exact Subtype.ext (Prod.ext h₂ (Prod.ext h₃ h₁))
    obtain ⟨i,_,_,hi⟩ := hg u hu hne
    have hz (j : ι) (h : ev (v j) a.val = 0) : 0 ≤ ev (v j) (0-(w i).val) := by
      have e := hi j (by rw [he,h]; simp)
      have hp' := hp i j
      rw [if_pos e] at hp'
      rw [ev_sub]
      simp [w,ev_cross,hp',show ev (v j) 0 = 0 by simp [ev]]
    obtain ⟨n,h⟩ := shift_nonnegative v _ _ a.property hz
    refine ⟨i,n,⟨_,h⟩,Subtype.ext ?_⟩
    change n • a.val = (w i).val + (0-(w i).val + n • a.val)
    abel


theorem coverP : StandardCover (ι := Fin 5) (lattice PentagonToric.ray) :=
  cover _ _ _ PentagonToric.adjacent_basis_det PentagonToric.supports GoodCone.Pentagon.all_faces

theorem coverH : StandardCover (ι := Fin 6) (lattice HexagonToric.ray) :=
  cover _ _ _ HexagonToric.adjacent_basis_det HexagonToric.supports GoodCone.Hexagon.all_faces

/-- The strict lattice points of the dual are the translate by the
primitive height character, including its unique minimal element. -/
theorem strict_lattice (ht : ∀ i, (v i).2.2 = 1) (m : Vec) :
    (∀ i, 0 < ev (v i) m) ↔ ∃ a : lattice v, m = (0,0,1) + a.val := by
  constructor
  · intro h
    have he : m - (0,0,1) ∈ lattice v := by
      intro i
      rw [ev_sub, show ev (v i) (0,0,1) = 1 by simp [ev,ht]]
      exact sub_nonneg.mpr (h i)
    exact ⟨⟨_,he⟩,by simp⟩
  · rintro ⟨a,rfl⟩ i
    rw [ev_add,show ev (v i) (0,0,1) = 1 by simp [ev,ht]]
    exact add_pos_of_pos_of_nonneg one_pos (a.property i)

end PolarVolumes.Toric
