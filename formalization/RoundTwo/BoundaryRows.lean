import RoundTwo.DBase

noncomputable section
namespace RoundTwo.Boundary
open MvPolynomial Finset Gen PolarVolumes.Incidence

variable {n : ℕ} {k : Type} [Field k] [CharZero k]
def liftRows (n : ℕ) (k : Type) [Field k] [Algebra (K n) k] :=
  Cyclic.specialize (rows n) (algebraMap (K n) k)

theorem generic_general (n : ℕ) : General (rows n) := by
  let f := algebraMap (Params n) (K n)
  have inj : Function.Injective f := IsFractionRing.injective _ _
  constructor
  · intro i j hij h
    have e : f (Cyclic.det (variablePair ℚ i) (variablePair ℚ j)) = f 0 := by
      simpa only [Cyclic.det,map_mul,map_sub,map_zero,rows,Cyclic.specialize,f] using h
    let t : Index n × Bool → ℚ := fun p =>
      if p.2 then if p.1 = j then 1 else 0 else if p.1 = i then 1 else 0
    have h' := congrArg (eval t) (inj e)
    simp [Cyclic.det, variablePair, t,hij] at h'
  · intro i j l hij hli hlj h
    have e : f (Cyclic.tri (variablePair ℚ i) (variablePair ℚ j) (variablePair ℚ l)) = f 0 := by
      simpa only [Cyclic.tri,Cyclic.det,map_mul,map_add,map_sub,map_zero,rows,Cyclic.specialize,f] using h
    let t : Index n × Bool → ℚ := fun p =>
      if p.2 then if p.1 = j then 1 else 0 else if p.1 = i then 1 else 0
    have h' := congrArg (eval t) (inj e)
    simp [Cyclic.tri,Cyclic.det,variablePair,t,hij,hli,hlj] at h'

omit [CharZero k] in
theorem map_general {k' : Type} [Field k'] (a : Index n → k × k) (g : General a)
    (φ : k →+* k') : General (Cyclic.specialize a φ) := by
  constructor
  · intro i j hij
    simpa only [Cyclic.det, Cyclic.specialize,map_mul,map_sub,map_zero]
      using (φ.injective.ne (g.pair i j hij))
  · intro i j l hij hli hlj
    simpa only [Cyclic.tri, Cyclic.det, Cyclic.specialize,map_mul,map_sub,map_add,map_zero]
      using (φ.injective.ne (g.tri i j l hij hli hlj))

theorem origin_sum (n : ℕ) :
    (∑ i, Cyclic.det (rows n i) (rows n (σ n i))) ≠ 0 := by
  let f := algebraMap (Params n) (K n)
  have inj : Function.Injective f := IsFractionRing.injective _ _
  intro h
  have e : f (∑ i, Cyclic.det (variablePair ℚ i) (variablePair ℚ (σ n i))) = f 0 := by
    simpa only [Cyclic.det,map_sum,map_mul,map_sub,map_zero,rows,Cyclic.specialize,f] using h
  let i : Index n := 0
  let t : Index n × Bool → ℚ := fun p =>
    if p.2 then if p.1 = σ n i then 1 else 0 else if p.1 = i then 1 else 0
  have h' := congrArg (eval t) (inj e)
  rw [map_sum,map_zero,Finset.sum_eq_single i] at h'
  · simp [Cyclic.det,variablePair,t] at h'
  · intro j _ hji
    by_cases hj : j = σ n i
    · have hne : σ n j ≠ i := fun he =>
        Cyclic.rotate_neighbors_ne n i (((σ n).symm_apply_eq.mpr he.symm).trans hj)
      simp only [Cyclic.det,variablePair,t,map_sub,map_mul,eval_X,ite_eq_right hji,ite_eq_right hne,ite_true,Bool.false_eq_true,ite_false,zero_mul,mul_zero,sub_zero]
    · simp only [Cyclic.det,variablePair,t,map_sub,map_mul,eval_X,ite_eq_right hji,ite_eq_right hj,ite_true,Bool.false_eq_true,ite_false,zero_mul,sub_zero]
  · simp

theorem origin_ne [Algebra (K n) k] (x : Fin 3 → k)
    (h₀ : x 0 = 0) (h₁ : x 1 = 0) (h₂ : x 2 = 1) :
    eval x (Cyclic.Nh (σ n) (liftRows n k) 0) ≠ 0 := by
  intro h
  have e := congrArg (eval x) (Cyclic.cyclic_hom (σ n) (liftRows n k) 0 (Cyclic.rotate_ne n))
  simp only [map_mul,h,mul_zero,map_sum,eval_C,map_prod] at e
  have hl (i : Index n) : eval x (Cyclic.L (liftRows n k i)) = 1 := by
    simp [Cyclic.L,h₀,h₁,h₂]
  simp only [hl,prod_const_one,mul_one] at e
  apply origin_sum n
  apply (algebraMap (K n) k).injective
  simpa only [map_sum,Cyclic.det,map_sub,map_mul,map_zero,liftRows,Cyclic.specialize] using e.symm

end RoundTwo.Boundary
