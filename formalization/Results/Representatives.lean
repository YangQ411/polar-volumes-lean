import Results.Apex
import Results.MonomialLocalization

noncomputable section
namespace PolarVolumes.Toric
open AddMonoidAlgebra GoodCone
open PentagonToric (Vec det)

variable {ι : Type} [Fintype ι] (v : ι → Vec)

abbrev Point (v : ι → Vec) := AddMonoidAlgebra ℂ (lattice v) →ₐ[ℂ] ℂ

def Represents (F : Point v) (x : ι → ℂ) : Prop :=
  ∀ a : lattice v, F (single a 1) = ∏ k, (x k) ^ (ev (v k) a.val).toNat

section Evaluation
variable {A : Type} [AddCancelCommMonoid A] (H : AddMonoidAlgebra ℂ A →ₐ[ℂ] ℂ)

def charValue (a : A) := H (single a 1)

theorem char_add (a b : A) :
    charValue H (a+b) = charValue H a * charValue H b := by
  simp [charValue,← map_mul,single_mul_single]

theorem char_zero : charValue H 0 = 1 := map_one H

theorem char_nat (a : A) (n : ℕ) :
    charValue H (n • a) = charValue H a ^ n := by
  simp [charValue,← map_pow,single_pow]
end Evaluation

def torusPart (H : AddMonoidAlgebra ℂ Std →ₐ[ℂ] ℂ) (z : ℤ) : ℂ :=
  charValue H (0,0,z)

theorem torusPart_ne_zero (H : AddMonoidAlgebra ℂ Std →ₐ[ℂ] ℂ) (z : ℤ) :
    torusPart H z ≠ 0 := by
  have e : torusPart H z * torusPart H (-z) = 1 := by
    unfold torusPart
    rw [← char_add, show ((0,0,z) : Std) + (0,0,-z) = 0 by simp, char_zero]
  exact left_ne_zero_of_mul (e.trans_ne one_ne_zero)

theorem torusPart_add (H : AddMonoidAlgebra ℂ Std →ₐ[ℂ] ℂ) (a b : ℤ) :
    torusPart H (a+b) = torusPart H a * torusPart H b := by
  unfold torusPart
  rw [← char_add]
  simp

theorem torusPart_mul (H : AddMonoidAlgebra ℂ Std →ₐ[ℂ] ℂ) (a b : ℤ) (ha : 0 ≤ a) :
    torusPart H (a*b) = torusPart H b ^ a.toNat := by
  unfold torusPart
  rw [← char_nat]
  simp [Int.toNat_of_nonneg ha]

section Factors
variable [DecidableEq ι]

def factor (i : ι) (z : ℂ) (k : ι) : ℂ := if k = i then z else 1

theorem prod_factor (i : ι) (z : ℂ) (e : ι → ℕ) :
    (∏ k, factor i z k ^ e k) = z ^ e i := by
  rw [Finset.prod_eq_single i]
  · simp [factor]
  · intro k _ hki
    simp [factor,hki]
  · simp

/-- The completion character can be distributed across any unimodular triple. -/
theorem completion_factors (r s t : ι) (hb : det (v r) (v s) (v t) = 1) (c : Vec)
    (H : AddMonoidAlgebra ℂ Std →ₐ[ℂ] ℂ) :
    ∃ u : ι → ℂ, (∀ k, u k ≠ 0) ∧ ∀ a : lattice v,
      torusPart H (ev c a.val) = ∏ k, u k ^ (ev (v k) a.val).toNat := by
  let d := ev c (cross (v s) (v t))
  let e := ev c (cross (v t) (v r))
  let f := ev c (cross (v r) (v s))
  refine ⟨fun k => factor r (torusPart H d) k * factor s (torusPart H e) k *
      factor t (torusPart H f) k,?_,?_⟩
  · have h (i k : ι) (z : ℤ) : factor i (torusPart H z) k ≠ 0 := by
      unfold factor
      split
      · exact torusPart_ne_zero H z
      · exact one_ne_zero
    exact fun k => mul_ne_zero (mul_ne_zero (h _ _ _) (h _ _ _)) (h _ _ _)
  intro a
  have hc : ev c a.val =
      ev (v r) a.val * d + ev (v s) a.val * e + ev (v t) a.val * f := by
    conv_lhs => rw [← reconstruct _ _ _ hb a.val]
    simp only [expand,ev_add,ev_z,d,e,f]
  simp only [mul_pow, Finset.prod_mul_distrib]
  rw [prod_factor,prod_factor,prod_factor,hc,torusPart_add,torusPart_add,
      torusPart_mul _ _ _ (a.property r),torusPart_mul _ _ _ (a.property s),
      torusPart_mul _ _ _ (a.property t)]

theorem chart_coordinates (i j : ι) (c : Vec)
    (r s t : ι) (hb : det (v r) (v s) (v t) = 1)
    (H : AddMonoidAlgebra ℂ Std →ₐ[ℂ] ℂ) :
    ∃ x : ι → ℂ, (∀ k, k ≠ i → k ≠ j → x k ≠ 0) ∧ ∀ a : lattice v,
      charValue H (localizeAt v i j c a) = ∏ k, x k ^ (ev (v k) a.val).toNat := by
  obtain ⟨u,hu,he⟩ := completion_factors v r s t hb c H
  let y := charValue H (1,0,0)
  let z := charValue H (0,1,0)
  refine ⟨fun k => factor i y k * factor j z k * u k,?_,?_⟩
  · intro k hki hkj
    simpa [factor,hki,hkj] using hu k
  intro a
  have e : localizeAt v i j c a =
      (ev (v i) a.val).toNat • ((1,0,0) : Std) +
      (ev (v j) a.val).toNat • ((0,1,0) : Std) + (0,0,ev c a.val) := by
    simp [localizeAt]
  simp only [mul_pow, Finset.prod_mul_distrib]
  rw [prod_factor,prod_factor,← he a,e,char_add,char_add,char_nat,char_nat]
  rfl
end Factors

/-- Extend a point along the actual monomial localization at the chart character. -/
theorem extend_point (i j : ι) (c : Vec) (hd : det (v i) (v j) c = 1)
    (hs : ∀ k, k ≠ i → k ≠ j → 0 < det (v i) (v j) (v k))
    (w : lattice v) (hw : w.val = cross (v i) (v j))
    (F : Point v) (hf : F (single w 1) ≠ 0) :
    ∃ H : AddMonoidAlgebra ℂ Std →ₐ[ℂ] ℂ, ∀ a : lattice v,
      charValue H (localizeAt v i j c a) = F (single a 1) := by
  let f := localizeAt v i j c
  have he : f w = (0,0,1) := by simp [f,localizeAt,hw,ev_left,ev_right,ev_cross,hd]
  have hu : IsAddUnit (f w) := by
    rw [he]
    exact ⟨⟨(0,0,1),(0,0,-1),by decide,by decide⟩,rfl⟩
  have surj (b : Std) : ∃ n : ℕ, ∃ a : lattice v, f a = b + n • f w := by
    let m : Vec := (b.1,b.2.1,b.2.2)
    let a := expand (v i) (v j) c m
    have hb : (ev (v i) a,ev (v j) a,ev c a) = m := coordinates _ _ _ hd _
    simp only [m,Prod.mk.injEq] at hb
    have hz (k : ι) (h : ev (v k) w.val = 0) : 0 ≤ ev (v k) a := by
      by_cases ki : k = i
      · rw [ki,hb.1]; exact Nat.cast_nonneg _
      by_cases kj : k = j
      · rw [kj,hb.2.1]; exact Nat.cast_nonneg _
      rw [hw,ev_cross] at h
      exact ((hs k ki kj).ne' h).elim
    obtain ⟨n,h⟩ := shift_nonnegative v a _ w.property hz
    refine ⟨n,⟨_,h⟩,?_⟩
    simp [f,localizeAt,hw,ev_left,ev_right,ev_cross,hd,hb.1,hb.2.1,hb.2.2,-nsmul_eq_mul]
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp
  let e := monomialLocalization ℂ f (localizeAt_inj v i j c hd) w hu surj
  let L := Localization.Away (single w (1 : ℂ))
  let G : L →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom (single w (1 : ℂ)) (f := F)
    (isUnit_iff_ne_zero.mpr hf)
  refine ⟨G.comp e.symm.toAlgHom,fun a => ?_⟩
  have ha : e (algebraMap _ L (single a (1 : ℂ))) = single (f a) 1 :=
    monomialLocalization_single ℂ f _ w hu surj a 1
  change G (e.symm (single (f a) 1)) = F _
  rw [← ha,e.symm_apply_apply]
  unfold G
  rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
  rfl

theorem represent_at [DecidableEq ι] (i j : ι) (c : Vec) (hd : det (v i) (v j) c = 1)
    (hs : ∀ k, k ≠ i → k ≠ j → 0 < det (v i) (v j) (v k))
    (r s t : ι) (hb : det (v r) (v s) (v t) = 1)
    (w : lattice v) (hw : w.val = cross (v i) (v j))
    (F : Point v) (hf : F (single w 1) ≠ 0) :
    ∃ x : ι → ℂ, (∀ k, k ≠ i → k ≠ j → x k ≠ 0) ∧ Represents v F x := by
  obtain ⟨H,hH⟩ := extend_point v i j c hd hs w hw F hf
  obtain ⟨x,hx,ha⟩ := chart_coordinates v i j c r s t hb H
  exact ⟨x,hx,fun a => (hH a).symm.trans (ha a)⟩

omit [Fintype ι] in
theorem nonzero_character (h : ∀ a b : lattice v, a+b = 0 → a = 0 ∧ b = 0)
    (F : Point v) (hne : F ≠ apexEvaluation h) :
    ∃ a : lattice v, a ≠ 0 ∧ F (single a 1) ≠ 0 := by
  classical
  by_contra! he
  apply hne
  apply AlgHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_on with
  | of a =>
    change F (single a 1) = apexEvaluation h (single a 1)
    by_cases ha : a = 0
    · subst a
      exact (map_one F).trans (map_one (apexEvaluation h)).symm
    · rw [he a ha,apex_single,ite_eq_right ha]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | smul z x hx => rw [map_smul,map_smul,hx]

theorem represent_nonvertex [DecidableEq ι] (next : ι → ι) (c : ι → Vec)
    (hd : ∀ i, det (v i) (v (next i)) (c i) = 1)
    (hs : ∀ i j, if j = i ∨ j = next i then det (v i) (v (next i)) (v j) = 0
      else 0 < det (v i) (v (next i)) (v j))
    (hg : good v next) (r s t : ι) (hb : det (v r) (v s) (v t) = 1)
    (F : Point v) (hne : F ≠ apexEvaluation (lattice_positive v r s t hb)) :
    ∃ (i : ι) (x : ι → ℂ), (∀ k, k ≠ i → k ≠ next i → x k ≠ 0) ∧ Represents v F x := by
  obtain ⟨a,ha,hf⟩ := nonzero_character v _ F hne
  let u : ℝ × Area.Plane := (a.val.2.2,![a.val.1,a.val.2.1])
  have he (j : ι) : form (v j) u = (ev (v j) a.val : ℝ) := by
    simp [u,form,ev]; ring
  have hu : u ∈ dual v := fun j => by rw [he]; exact_mod_cast a.property j
  have hn : u ≠ 0 := by
    intro e
    have h₁ := congrArg Prod.fst e
    have h₂ := congrFun (congrArg Prod.snd e) 0
    have h₃ := congrFun (congrArg Prod.snd e) 1
    simp [u] at h₁ h₂ h₃
    exact ha (Subtype.ext (Prod.ext h₂ (Prod.ext h₃ h₁)))
  obtain ⟨i,_,_,hi⟩ := hg u hu hn
  have hcross : cross (v i) (v (next i)) ∈ lattice v := by
    intro k
    rw [ev_cross]
    have h := hs i k
    split at h <;> omega
  let w : lattice v := ⟨_,hcross⟩
  have hz (k : ι) (h : ev (v k) a.val = 0) : 0 ≤ ev (v k) (0-w.val) := by
    have e := hi k (by rw [he,h]; simp)
    have h' := hs i k
    rw [ite_eq_left e] at h'
    rw [ev_sub]
    simp [w,ev_cross,h',show ev (v k) 0 = 0 by simp [ev]]
  obtain ⟨n,h⟩ := shift_nonnegative v _ _ a.property hz
  let b : lattice v := ⟨_,h⟩
  have eq : n • a = w + b := by
    apply Subtype.ext
    change n • a.val = w.val + (0-w.val+n • a.val)
    abel
  have hw : charValue F w ≠ 0 := by
    have h' := char_nat F a n
    rw [eq,char_add] at h'
    exact left_ne_zero_of_mul (h'.trans_ne (pow_ne_zero n hf))
  have hpos (k : ι) (hki : k ≠ i) (hkj : k ≠ next i) :
      0 < det (v i) (v (next i)) (v k) := by
    simpa [hki,hkj] using hs i k
  exact ⟨i,represent_at v i _ _ (hd i) hpos r s t hb w rfl F hw⟩

theorem representativeP (F : Point PentagonToric.ray)
    (hne : F ≠ apexEvaluation (lattice_positive _ _ _ _ PentagonToric.full_basis_det)) :
    ∃ (i : Fin 5) (x : Fin 5 → ℂ),
      (∀ k, k ≠ i → k ≠ PentagonToric.nextIndex i → x k ≠ 0) ∧
      Represents PentagonToric.ray F x :=
  represent_nonvertex _ _ _ PentagonToric.adjacent_basis_det PentagonToric.supports
    Pentagon.all_faces _ _ _ PentagonToric.full_basis_det F hne

theorem representativeH (F : Point HexagonToric.ray)
    (hne : F ≠ apexEvaluation (lattice_positive _ _ _ _ HexagonToric.full_basis_det)) :
    ∃ (i : Fin 6) (x : Fin 6 → ℂ),
      (∀ k, k ≠ i → k ≠ HexagonToric.nextIndex i → x k ≠ 0) ∧
      Represents HexagonToric.ray F x :=
  represent_nonvertex _ _ _ HexagonToric.adjacent_basis_det HexagonToric.supports
    Hexagon.all_faces _ _ _ HexagonToric.full_basis_det F hne

end PolarVolumes.Toric
end
