import WeightsPeriod
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Localization

noncomputable section
open Real Module Submodule P2B
namespace P3A

theorem ivec_inj {n : ℕ} : Function.Injective (@ivec n) := by
  intro x y h
  funext i
  exact Int.cast_injective (congrFun h i : (x i : ℝ) = y i)

def emb (n : ℕ) : Z n →ₗ[ℤ] E n :=
  AddMonoidHom.toIntLinearMap
    { toFun := ivec
      map_zero' := by funext i; simp [ivec]
      map_add' := by intros; funext i; simp [ivec] }

variable (S : Submodule ℝ (E 3)) (F : S ≃ₗ[ℝ] E 2)
  (per : ∀ x : S, (∃ z : Z 3, (x : E 3) = ivec z) ↔ ∃ y : Z 2, F x = ivec y)

def proj : Z 3 →ₗ[ℤ] (E 3 ⧸ S) :=
  (S.mkQ.restrictScalars ℤ).comp (emb 3)

theorem proj_spec (z : Z 3) : z ∈ (proj S).ker ↔ ivec z ∈ S := by
  change S.mkQ (ivec z) = 0 ↔ _
  exact Submodule.Quotient.mk_eq_zero S

include per in
theorem integralEquiv :
    ∃ B : Z 2 ≃ₗ[ℤ] (proj S).ker, ∀ y, ivec (B y).val = (F.symm (ivec y) : E 3) := by
  have pre (y : Z 2) : ∃ z : (proj S).ker, ivec z.val = (F.symm (ivec y) : E 3) := by
    obtain ⟨z,hz⟩ := (per (F.symm (ivec y))).mpr ⟨y, F.apply_symm_apply _⟩
    exact ⟨⟨z,(proj_spec S z).mpr (hz ▸ (F.symm (ivec y)).property)⟩,hz.symm⟩
  choose b hb using pre
  let a : Z 2 →ₗ[ℤ] (proj S).ker := AddMonoidHom.toIntLinearMap
    { toFun := b
      map_zero' := by
        apply Subtype.ext
        apply ivec_inj
        simp [hb,show ivec (0 : Z 2) = 0 from map_zero (emb 2),
          show ivec (0 : Z 3) = 0 from map_zero (emb 3)]
      map_add' := by
        intro x y
        apply Subtype.ext
        apply ivec_inj
        change ivec (b (x+y)).val = ivec ((b x).val + (b y).val)
        rw [show ∀ n (u v : Z n), ivec (u+v) = ivec u + ivec v from
          fun n u v => map_add (emb n) u v,hb,hb,hb,
          show ivec (x+y) = ivec x + ivec y from map_add (emb 2) x y,
          map_add,Submodule.coe_add] }
  have hi : Function.Injective a := by
    intro x y h
    apply ivec_inj
    apply F.symm.injective
    apply Subtype.ext
    rw [← hb, ← hb, show b x = b y from h]
  have hs : Function.Surjective a := by
    intro z
    let x : S := ⟨ivec z.val, (proj_spec S z.val).mp z.property⟩
    obtain ⟨y,hy⟩ := (per x).mp ⟨z.val, rfl⟩
    refine ⟨y,Subtype.ext (ivec_inj ?_)⟩
    change ivec (b y).val = (x : E 3)
    rw [hb, ← hy, F.symm_apply_apply]
  exact ⟨LinearEquiv.ofBijective a ⟨hi,hs⟩,hb⟩

include per in
theorem transversal :
    ∃ w : Z 3, proj S w ≠ 0 ∧ ∀ z : Z 3, ∃ m : ℤ, m • proj S w = proj S z := by
  obtain ⟨B,hB⟩ := integralEquiv S F per
  have hd : finrank ℤ (proj S).range = 1 := by
    have he := (proj S).ker.finrank_quotient_add_finrank
    rw [(proj S).quotKerEquivRange.finrank_eq, ← B.finrank_eq] at he
    simp [Z] at he
    exact he
  have : IsTorsionFree ℤ (E 3 ⧸ S) := Module.IsTorsionFree.trans ℝ
  have : Module.Finite ℤ (proj S).range := Module.Finite.range _
  have : Module.Free ℤ (proj S).range := Module.free_of_finite_type_torsion_free'
  obtain ⟨u,hu,hspan⟩ := finrank_eq_one_iff'.mp hd
  obtain ⟨w,hw⟩ := u.property
  refine ⟨w, ?_, ?_⟩
  · rw [hw]
    exact fun eq => hu (Subtype.ext eq)
  · intro z
    obtain ⟨m,hm⟩ := hspan ((proj S).rangeRestrict z)
    exact ⟨m,by rw [hw]; exact congrArg Subtype.val hm⟩


theorem extendIntegral (B : Z 2 ≃ₗ[ℤ] (proj S).ker) (w : Z 3)
    (nw : proj S w ≠ 0) (sp : ∀ z : Z 3, ∃ m : ℤ, m • proj S w = proj S z) :
    ∃ U : (ℤ × Z 2) ≃ₗ[ℤ] Z 3, ∀ m y, U (m,y) = m • w + (B y).val := by
  let A := (LinearMap.toSpanSingleton ℤ (Z 3) w).coprod
    ((proj S).ker.subtype.comp B.toLinearMap)
  have formula (m y) : A (m,y) = m • w + (B y).val := rfl
  have hi : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨m,y⟩ h
    rw [formula] at h
    have hp := congrArg (proj S) h
    rw [map_add, map_smul, LinearMap.map_coe_ker, add_zero, map_zero] at hp
    have : IsTorsionFree ℤ (E 3 ⧸ S) := Module.IsTorsionFree.trans ℝ
    have hm := (smul_eq_zero_iff_left nw).mp hp
    subst m
    rw [zero_smul, zero_add] at h
    have hy : y = 0 := B.injective (by rw [map_zero]; exact Subtype.ext h)
    rw [hy]; rfl
  have hs : Function.Surjective A := by
    intro z
    obtain ⟨m,hm⟩ := sp z
    have hz : z - m • w ∈ (proj S).ker := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hm, sub_self]
    refine ⟨(m,B.symm ⟨_,hz⟩),?_⟩
    rw [formula,B.apply_symm_apply]
    exact add_comm _ _ |>.trans (sub_add_cancel _ _)
  exact ⟨LinearEquiv.ofBijective A ⟨hi,hs⟩,formula⟩

theorem extendReal (w : Z 3) (nw : proj S w ≠ 0) :
    ∃ A : (ℝ × E 2) ≃ₗ[ℝ] E 3, ∀ t x, A (t,x) = t • ivec w + (F.symm x : E 3) := by
  let L := (LinearMap.toSpanSingleton ℝ (E 3) (ivec w)).coprod
    (S.subtype.comp F.symm.toLinearMap)
  have formula (t x) : L (t,x) = t • ivec w + (F.symm x : E 3) := rfl
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨t,x⟩ h
    rw [formula] at h
    have hp := congrArg S.mkQ h
    rw [map_add, map_smul, map_zero, show S.mkQ (F.symm x) = 0 from
      (Submodule.Quotient.mk_eq_zero S).mpr (F.symm x).property, add_zero] at hp
    have ht := (smul_eq_zero_iff_left (show S.mkQ (ivec w) ≠ 0 from nw)).mp hp
    subst t
    rw [zero_smul, zero_add] at h
    have hx : x = 0 := F.symm.injective (by rw [map_zero]; exact Subtype.ext h)
    rw [hx]; rfl
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L) (by simp [finrank_prod,E])).mp hi
  exact ⟨LinearEquiv.ofBijective L ⟨hi,hs⟩,formula⟩

include per in
theorem splitLattice :
    ∃ (w : Z 3) (U : (ℤ × Z 2) ≃ₗ[ℤ] Z 3) (A : (ℝ × E 2) ≃ₗ[ℝ] E 3),
       (∀ t x, A (t,x) = t • ivec w + (F.symm x : E 3)) ∧
       (∀ (m : ℤ) y, A (m,ivec y) = ivec (U (m,y))) := by
  obtain ⟨B,hB⟩ := integralEquiv S F per
  obtain ⟨w,nw,sp⟩ := transversal S F per
  obtain ⟨U,hU⟩ := extendIntegral S B w nw sp
  obtain ⟨A,hA⟩ := extendReal S F w nw
  refine ⟨w,U,A,hA,?_⟩
  intro m y
  rw [hA,hU,← hB,Int.cast_smul_eq_zsmul]
  exact (congrArg (· + emb 3 (B y).val) (map_smul (emb 3) m w).symm).trans
    (map_add (emb 3) _ _).symm

#check extendIntegral
#print axioms extendIntegral
#check extendReal
#print axioms extendReal
#check splitLattice
#print axioms splitLattice
#check integralEquiv
#print axioms integralEquiv
#check transversal
#print axioms transversal
end P3A