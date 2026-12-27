import Weights
import WeightsLattice

noncomputable section
open Real Module Submodule P2B
namespace P3A

def loop3 (w : Z 3) : Circle →* T :=
  MonoidHom.mk' (fun u i => u ^ (w i))
    (fun u v => funext fun i => mul_zpow u v (w i))

theorem loop3_exp (w : Z 3) (t : ℝ) : loop3 w (Circle.exp t) = expV (t • ivec w) := by
  funext i
  change Circle.exp t ^ (w i) = Circle.exp (t * (w i))
  rw [mul_comm, Circle.exp_intCast_mul]

theorem loop3_cont (w : Z 3) : Continuous (loop3 w) :=
  continuous_pi fun i => continuous_id.zpow (w i)

theorem expV_one {n : ℕ} (x : E n) :
    expV x = 1 ↔ ∃ z : Z n, x = (2*π) • ivec z := by
  constructor
  · intro h
    choose z hz using fun i => Circle.exp_eq_one.mp (show Circle.exp (x i) = 1 from congrFun h i)
    exact ⟨z,funext fun i => (hz i).trans (mul_comm _ _)⟩
  · rintro ⟨z,rfl⟩
    exact (expV_period _).mpr ⟨z,rfl⟩

theorem expV_zero {n : ℕ} : expV (0 : E n) = 1 := funext fun _ => Circle.exp_zero

variable {H : Subgroup T} (S : Submodule ℝ (E 3)) (F : S ≃ₗ[ℝ] E 2)
  (e : H ≃ₜ* T2)
  (link : ∀ x : E 2, (e.symm (expV x)).val = expV (F.symm x : E 3))
  (w : Z 3) (U : (ℤ × Z 2) ≃ₗ[ℤ] Z 3) (A : (ℝ × E 2) ≃ₗ[ℝ] E 3)
  (hA : ∀ t x, A (t,x) = t • ivec w + (F.symm x : E 3))
  (hU : ∀ (m : ℤ) y, A (m,ivec y) = ivec (U (m,y)))

include link hA hU in
theorem splitGlobal :
    ∃ Q : (Circle × T2) ≃ₜ* T, (∀ t x, Q (t,x) = loop3 w t * (e.symm x).val) ∧
      (∀ t x, Q (Circle.exp t,expV x) = expV (A (t,x))) ∧ Primitive w := by
  let q : (Circle × T2) →* T := MonoidHom.mk' (fun p =>
    loop3 w p.1 * (e.symm p.2).val) (by
      intro p r
      simp only [Prod.fst_mul,Prod.snd_mul,map_mul,Subgroup.coe_mul]
      exact mul_mul_mul_comm _ _ _ _)
  have hq (t x) : q (Circle.exp t,expV x) = expV (A (t,x)) := by
    change loop3 w (Circle.exp t) * (e.symm (expV x)).val = _
    rw [loop3_exp,link,hA,expV_add]
  have hi : Function.Injective q := by
    rw [injective_iff_map_eq_one]
    rintro ⟨u,v⟩ h
    obtain ⟨t,rfl⟩ := Circle.exp_surjective u
    obtain ⟨x,rfl⟩ := expV_surj v
    rw [hq,expV_one] at h
    obtain ⟨z,hz⟩ := h
    obtain ⟨⟨m,y⟩,rfl⟩ := U.surjective z
    rw [← hU,← map_smul, A.injective.eq_iff] at hz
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
  have hc : Continuous q := ((loop3_cont w).comp continuous_fst).mul
    (continuous_subtype_val.comp (e.symm.continuous.comp continuous_snd))
  let m := MulEquiv.ofBijective q ⟨hi,hs⟩
  let Q : (Circle × T2) ≃ₜ* T := { m with
    continuous_toFun := hc
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := m.toEquiv) hc }
  refine ⟨Q,fun _ _ => rfl,hq,primitive_of_unit_weight w ?_⟩
  intro t ht
  have eq : q (Circle.exp t,1) = 1 := by
    change loop3 w (Circle.exp t) * (e.symm 1).val = 1
    rw [loop3_exp,map_one,Subgroup.coe_one,mul_one]
    exact ht
  exact congrArg Prod.fst (hi (eq.trans (map_one q).symm))

#check splitGlobal
#print axioms splitGlobal
end P3A