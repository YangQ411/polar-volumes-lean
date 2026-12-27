import Geo.RankLattice

noncomputable section
open Real Module Submodule P2B P3A
namespace Geo

variable {H : Subgroup T} {S : Submodule ℝ (E 3)}
set_option maxHeartbeats 2000000

theorem realLift (U : (ℤ × Z 2) ≃ₗ[ℤ] Z 3) :
    ∃ A : (ℝ × E 2) ≃ₗ[ℝ] E 3,
      (∀ (m : ℤ) y, A (m,ivec y) = ivec (U (m,y))) ∧
      ∀ t x, A (t,x) = t • ivec (U (1,0)) + x 0 • ivec (U (0,coordZ 0)) +
        x 1 • ivec (U (0,coordZ 1)) := by
  let a := U (1,0)
  let b := U (0,coordZ 0)
  let c := U (0,coordZ 1)
  let L : (ℝ × E 2) →ₗ[ℝ] E 3 :=
    { toFun := fun z => z.1 • ivec a + z.2 0 • ivec b + z.2 1 • ivec c
      map_add' := by
        intro x y
        simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul]
        abel
      map_smul' := by
        intro r x
        simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_assoc,smul_add,RingHom.id_apply] }
  have lat (m : ℤ) (y : Z 2) : L (m,ivec y) = ivec (U (m,y)) := by
    have hy : (m,y) = m • ((1,0) : ℤ × Z 2) + y 0 • ((0,coordZ 0) : ℤ × Z 2) +
        y 1 • ((0,coordZ 1) : ℤ × Z 2) := by
      apply Prod.ext
      · simp
      · funext i; fin_cases i <;> simp [coordZ]
    change (m:ℝ) • ivec a + (y 0:ℝ) • ivec b + (y 1:ℝ) • ivec c = emb 3 (U (m,y))
    rw [hy]
    simp only [map_add,map_smul,Int.cast_smul_eq_zsmul]
    rfl
  have hs : Function.Surjective L := by
    have inc (z : Z 3) : ivec z ∈ L.range := by
      obtain ⟨⟨m,y⟩,rfl⟩ := U.surjective z
      exact ⟨_,lat m y⟩
    intro x
    let w (i : Fin 3) : Z 3 := Pi.single i 1
    have eq : x = x 0 • ivec (w 0) + x 1 • ivec (w 1) + x 2 • ivec (w 2) := by
      funext i; fin_cases i <;> simp [w,ivec]
    change x ∈ L.range
    rw [eq]
    exact L.range.add_mem (L.range.add_mem (L.range.smul_mem _ (inc _))
      (L.range.smul_mem _ (inc _))) (L.range.smul_mem _ (inc _))
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L)
    (by simp [finrank_prod,E])).mpr hs
  exact ⟨LinearEquiv.ofBijective L ⟨hi,hs⟩,lat,fun _ _ => rfl⟩

theorem compactLift (U : (ℤ × Z 2) ≃ₗ[ℤ] Z 3) (A : (ℝ × E 2) ≃ₗ[ℝ] E 3)
    (lat : ∀ (m : ℤ) y, A (m,ivec y) = ivec (U (m,y)))
    (formula : ∀ t x, A (t,x) = t • ivec (U (1,0)) + x 0 • ivec (U (0,coordZ 0)) +
        x 1 • ivec (U (0,coordZ 1))) :
    ∃ Q : (Circle × T2) ≃ₜ* T, (∀ t x, Q (Circle.exp t,expV x) = expV (A (t,x))) ∧
      ∀ t x, Q (t,x) = loop3 (U (1,0)) t * loop3 (U (0,coordZ 0)) (x 0) *
        loop3 (U (0,coordZ 1)) (x 1) := by
  let a := U (1,0)
  let b := U (0,coordZ 0)
  let c := U (0,coordZ 1)
  let q : (Circle × T2) →* T := MonoidHom.mk' (fun p =>
    loop3 a p.1 * loop3 b (p.2 0) * loop3 c (p.2 1)) (by
      intro p r
      simp only [Prod.fst_mul,Prod.snd_mul,Pi.mul_apply,map_mul]
      ac_rfl)
  have hq (t x) : q (Circle.exp t,expV x) = expV (A (t,x)) := by
    change loop3 a (Circle.exp t) * loop3 b (Circle.exp (x 0)) * loop3 c (Circle.exp (x 1)) = _
    rw [loop3_exp,loop3_exp,loop3_exp,formula,expV_add,expV_add]
  have hi : Function.Injective q := by
    rw [injective_iff_map_eq_one]
    rintro ⟨u,v⟩ h
    obtain ⟨t,rfl⟩ := Circle.exp_surjective u
    obtain ⟨x,rfl⟩ := expV_surj v
    rw [hq,expV_one] at h
    obtain ⟨z,hz⟩ := h
    obtain ⟨⟨m,y⟩,rfl⟩ := U.surjective z
    rw [← lat,← map_smul, A.injective.eq_iff] at hz
    have ht : t = (2*π)*(m : ℝ) := congrArg Prod.fst hz
    have hx : x = (2*π) • ivec y := congrArg Prod.snd hz
    apply Prod.ext
    · exact Circle.exp_eq_one.mpr ⟨m,ht.trans (mul_comm _ _)⟩
    · exact (expV_one x).mpr ⟨y,hx⟩
  have hs : Function.Surjective q := by
    intro z
    obtain ⟨v,rfl⟩ := expV_surj z
    obtain ⟨⟨t,x⟩,rfl⟩ := A.surjective v
    exact ⟨_,hq t x⟩

  have hc : Continuous q := (((loop3_cont a).comp continuous_fst).mul
    ((loop3_cont b).comp ((continuous_apply 0).comp continuous_snd))).mul
      ((loop3_cont c).comp ((continuous_apply 1).comp continuous_snd))
  let m := MulEquiv.ofBijective q ⟨hi,hs⟩
  let Q : (Circle × T2) ≃ₜ* T := { m with
    continuous_toFun := hc
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := m.toEquiv) hc }
  exact ⟨Q,hq,fun _ _ => rfl⟩

/-- The first coordinate is the collapsing primitive circle. The other
two parameters describe a complementary torus, not a Reeb subgroup. -/
structure SideSplit (H : Subgroup T) (S : Submodule ℝ (E 3)) where
  e : H ≃ₜ* Circle
  U : (ℤ × Z 2) ≃ₗ[ℤ] Z 3
  A : (ℝ × E 2) ≃ₗ[ℝ] E 3
  Q : (Circle × T2) ≃ₜ* T
  primitive : Primitive (U (1,0))
  member : ivec (U (1,0)) ∈ S
  lattice_eq : ∀ (m : ℤ) y, A (m,ivec y) = ivec (U (m,y))
  exp_eq : ∀ t x, Q (Circle.exp t,expV x) = expV (A (t,x))
  circle_eq : ∀ t, Q (t,1) = (e.symm t).val
  real_eq : ∀ t x, A (t,x) = t • ivec (U (1,0)) + x 0 • ivec (U (0,coordZ 0)) +
        x 1 • ivec (U (0,coordZ 1))

theorem sideSplit (e : H ≃ₜ* Circle) (hd : finrank ℝ S = 1)
    (inside : ∀ u : E 3, (∀ t : ℝ, P2B.orbit u t ∈ H) → u ∈ S) :
    ∃ B : SideSplit H S, B.e = e := by
  obtain ⟨w,hw,prim,per⟩ := integralLoop e
  have hm : ivec w ∈ S := inside _ (fun t => by
    change expV (t • ivec w) ∈ H
    rw [← loop3_exp,← hw]
    exact (e.symm _).property)
  obtain ⟨B,hB⟩ := axisLattice w hd hm per
  obtain ⟨U,hU⟩ := completeAxis B
  have eq : U (1,0) = w := by rw [hU,hB,one_smul]
  obtain ⟨A,lat,f⟩ := realLift U
  obtain ⟨Q,hq,sp⟩ := compactLift U A lat f
  refine ⟨⟨e,U,A,Q,eq.symm ▸ prim,eq.symm ▸ hm,lat,hq,?_,f⟩,rfl⟩
  intro t
  rw [sp,eq,hw,Pi.one_apply,Pi.one_apply,map_one,map_one,mul_one,mul_one]

namespace SideSplit
variable (B : SideSplit H S)

theorem inStabilizer (t : Circle) (x : T2) : B.Q (t,x) ∈ H ↔ x = 1 := by
  constructor
  · intro h
    let k : H := ⟨_,h⟩
    have eq : B.Q (B.e k,1) = B.Q (t,x) := by
      rw [B.circle_eq,B.e.symm_apply_apply]
    exact congrArg Prod.snd (B.Q.injective eq.symm)
  · rintro rfl
    rw [B.circle_eq]
    exact (B.e.symm t).property

theorem axis (t : ℝ) : (B.e.symm (Circle.exp t)).val = wind (B.U (1,0)) t := by
  have he := B.exp_eq t 0
  rw [expV_zero,B.circle_eq,B.real_eq] at he
  change _ = expV (t • ivec (B.U (1,0)))
  simpa only [Pi.zero_apply,zero_smul,add_zero] using he

end SideSplit
end Geo
