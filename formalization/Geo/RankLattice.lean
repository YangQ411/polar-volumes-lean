import Corner

noncomputable section
open Real Module Submodule P2B P3A
namespace Geo

variable {H : Subgroup T} {S : Submodule ℝ (E 3)}

set_option maxHeartbeats 2000000

/-- A faithful rotation of the full stabilizer is onto as soon as there is
a nonzero infinitesimal stabilizer vector. -/
theorem circleFull [CompactSpace H] (χ : H →* Circle) (hc : Continuous χ)
    (hi : Function.Injective χ) (hd : finrank ℝ S = 1)
    (inside : ∀ x : S, expV (x : E 3) ∈ H) :
    ∃ e : H ≃ₜ* Circle, (∀ h, e h = χ h) ∧ ConnectedSpace H := by
  obtain ⟨x,hx,_⟩ := finrank_eq_one_iff'.mp hd
  obtain ⟨c,he⟩ := rotationSpeed (fun t : ℝ => χ (tor S inside (t • x)))
    (hc.comp ((tor_cont S inside).comp (by fun_prop)))
    (by rw [zero_smul,tor_zero,map_one])
    (fun t s => by rw [add_smul,tor_add,map_mul])
  have hn : c ≠ 0 := by
    intro eq
    apply hx
    apply Subtype.ext
    funext i
    apply eq_speed
    intro t
    have ht := hi (show χ (tor S inside (t • x)) = χ (tor S inside (t • (0:S))) by
      rw [he,eq,mul_zero,Circle.exp_zero,smul_zero,tor_zero,map_one])
    exact congrFun (congrArg Subtype.val ht) i
  have hs : Function.Surjective χ := by
    intro u
    obtain ⟨t,rfl⟩ := Circle.exp_surjective u
    exact ⟨tor S inside ((t / c) • x),by rw [he,div_mul_cancel₀ _ hn]⟩
  let m := MulEquiv.ofBijective χ ⟨hi,hs⟩
  let e : H ≃ₜ* Circle := { m with
    continuous_toFun := hc
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := m.toEquiv) hc }
  exact ⟨e,fun _ => rfl,Function.Surjective.connectedSpace e.symm.surjective e.symm.continuous⟩

theorem integralLoop (e : H ≃ₜ* Circle) :
    ∃ w : Z 3, (∀ t, (e.symm t).val = loop3 w t) ∧ Primitive w ∧
      ∀ t, expV (t • ivec w) = 1 → Circle.exp t = 1 := by
  have power (i : Fin 3) : ∃ n : ℤ, ∀ u : Circle, (e.symm u).val i = u ^ n := by
    let g := MonoidHom.mk' (fun u : Circle => (e.symm u).val i)
      (by intro u v; rw [map_mul]; rfl)
    exact (circlePower g ((continuous_apply i).comp
      (continuous_subtype_val.comp e.symm.continuous))).exists
  choose w hw using power
  have loop (t : Circle) : (e.symm t).val = loop3 w t := funext fun i => hw i t
  have per (t : ℝ) (ht : expV (t • ivec w) = 1) : Circle.exp t = 1 := by
    apply e.symm.injective
    apply Subtype.ext
    rw [loop,loop3_exp,ht,map_one,Subgroup.coe_one]
  exact ⟨w,loop,primitive_of_unit_weight w per,per⟩

theorem axisLattice (w : Z 3) (hd : finrank ℝ S = 1)
    (hm : ivec w ∈ S) (per : ∀ t, expV (t • ivec w) = 1 → Circle.exp t = 1) :
    ∃ B : ℤ ≃ₗ[ℤ] (proj S).ker, ∀ m, (B m).val = m • w := by
  have hn : ivec w ≠ 0 := fun h => Circle.exp_pi_ne_one
    (per π (by rw [h,smul_zero,expV_zero]))
  have nw : w ≠ 0 := fun h => hn (by rw [h]; exact map_zero (emb 3))
  have span : ℝ ∙ ivec w = S := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm)) ((finrank_span_singleton hn).trans hd.symm)
  let a : ℤ →ₗ[ℤ] (proj S).ker :=
    LinearMap.toSpanSingleton ℤ _ (⟨w,(proj_spec S w).mpr hm⟩ : (proj S).ker)
  have hi : Function.Injective a := by
    intro x y h
    exact (smul_left_inj nw).mp (congrArg Subtype.val h)
  have hs : Function.Surjective a := by
    intro z
    have hz := (proj_spec S z.val).mp z.property
    have hz : ivec z.val ∈ ℝ ∙ ivec w := (le_of_eq span.symm) hz
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hz
    have hp := per ((2*π)*t) (by
      rw [mul_smul,ht,expV_period]
      exact ⟨_,rfl⟩)
    obtain ⟨m,he⟩ := Circle.exp_eq_one.mp hp
    have ht' : t = (m : ℝ) := mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
      (he.trans (mul_comm _ _))
    refine ⟨m,Subtype.ext (ivec_inj ?_)⟩
    change emb 3 (m • w) = ivec z.val
    rw [map_smul,← ht,ht',Int.cast_smul_eq_zsmul]
    rfl
  exact ⟨LinearEquiv.ofBijective a ⟨hi,hs⟩,fun _ => rfl⟩

/-- Extend the saturated stabilizer lattice by lifting a basis of its
torsion-free quotient. -/
theorem completeAxis (B : ℤ ≃ₗ[ℤ] (proj S).ker) :
    ∃ U : (ℤ × Z 2) ≃ₗ[ℤ] Z 3, ∀ m, U (m,0) = (B m).val := by
  let P := proj S
  have hd : finrank ℤ P.range = 2 := by
    have he := (proj S).ker.finrank_quotient_add_finrank
    rw [(proj S).quotKerEquivRange.finrank_eq, ← B.finrank_eq] at he
    simpa [Z,P] using he
  have : IsTorsionFree ℤ (E 3 ⧸ S) := Module.IsTorsionFree.trans ℝ
  have : Module.Finite ℤ P.range := Module.Finite.range _
  have : Module.Free ℤ P.range := Module.free_of_finite_type_torsion_free'
  let C : Z 2 ≃ₗ[ℤ] P.range := LinearEquiv.ofFinrankEq _ _ (by rw [hd]; simp [Z])
  obtain ⟨f,hf⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  have sect (y : P.range) : P (f y) = y.val := congrArg Subtype.val (DFunLike.congr_fun hf y)
  let A := (P.ker.subtype.comp B.toLinearMap).coprod (f.comp C.toLinearMap)
  have formula (m y) : A (m,y) = (B m).val + f (C y) := rfl
  have hi : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨m,y⟩ h
    rw [formula] at h
    have hp := congrArg P h
    rw [map_add,show P (B m) = 0 from (B m).property,zero_add,sect,map_zero] at hp
    have hy := C.injective (show C y = C 0 by rw [map_zero]; exact Subtype.ext hp)
    subst y
    rw [map_zero,map_zero,add_zero] at h
    have hm := B.injective (show B m = B 0 by rw [map_zero]; exact Subtype.ext h)
    rw [hm]; rfl
  have hs : Function.Surjective A := by
    intro z
    let y := C.symm (P.rangeRestrict z)
    have hz : z - f (C y) ∈ P.ker := by
      rw [LinearMap.mem_ker,map_sub,sect,show C y = _ from C.apply_symm_apply _]
      exact sub_self (P z)
    refine ⟨(B.symm ⟨_,hz⟩,y),?_⟩
    rw [formula,B.apply_symm_apply]
    exact sub_add_cancel _ _
  exact ⟨LinearEquiv.ofBijective A ⟨hi,hs⟩,fun m => by
    change A (m,0) = _
    rw [formula,map_zero,map_zero,add_zero]⟩

end Geo
