import Geo.GlobalHull

/-! Recognition of primitive labels in the given lattice. -/
open Set P2B P3A Filter Topology Module
noncomputable section
namespace Geo

variable {n m : Z 3} {v w : E 3} {x y z : P6.Dual} {b : E 3}

theorem primitive_nonzero (p : Primitive n) : ivec n ≠ 0 := by
  intro hn
  have h := p 0 (fun i => by
    rw [zero_dvd_iff]
    exact Int.cast_injective (α := ℝ) (by rw [Int.cast_zero]; exact congrFun hn i))
  exact h.ne_zero rfl

/-- A multiplier taking one primitive lattice vector to another
is an integer unit. -/
theorem primitive_scale (p : Primitive n) (q : Primitive m)
    {a : ℝ} (ha : a • ivec n = ivec m) : a = 1 ∨ a = -1 := by
  let I : Ideal ℤ := {
    carrier := {d | ∃ k : ℤ, (k : ℝ) = a * d}
    zero_mem' := ⟨0,by simp⟩
    add_mem' := by
      rintro i j ⟨k,hk⟩ ⟨l,hl⟩
      exact ⟨k+l,by rw [Int.cast_add,Int.cast_add,hk,hl,mul_add]⟩
    smul_mem' := by
      rintro d i ⟨k,hk⟩
      refine ⟨d*k,?_⟩
      change ((d*k : ℤ) : ℝ) = a * ((d*i : ℤ) : ℝ)
      rw [Int.cast_mul,Int.cast_mul,hk]
      ring }
  have unit : IsUnit (Submodule.IsPrincipal.generator I) :=
    p _ fun i => (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp
      ⟨m i, (congrFun ha i).symm⟩
  have top := I.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem I) unit
  have one : (1 : ℤ) ∈ I := by rw [top]; trivial
  obtain ⟨k,hk⟩ := one
  rw [Int.cast_one,mul_one] at hk
  subst a
  have hku : IsUnit k := q k (fun i => ⟨n i,by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_mul]
    exact (congrFun ha i).symm⟩)
  rcases Int.isUnit_eq_one_or hku with rfl | rfl <;> norm_num

/-- Two different points at level 1/2 impose two independent constraints.
The common annihilator in the three-dimensional Lie algebra is a line. -/
theorem annihilator_line (hx : x b = 1/2) (hy : y b = 1/2) (hne : x ≠ y)
    (hv : v ≠ 0) (hxv : x v = 0) (hyv : y v = 0)
    (hxw : x w = 0) (hyw : y w = 0) : ∃ a : ℝ, a • v = w := by
  have hh : ∃ u, x u ≠ y u := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  obtain ⟨u,hu⟩ := hh
  let L := x.toLinearMap.prod y.toLinearMap
  have surj : Function.Surjective L := by
    rintro ⟨r,s⟩
    let t := (r - s) / (x u - y u)
    have ht : t * (x u - y u) = r - s :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hu)
    let d := 2 * (r - t * x u)
    refine ⟨t • u + d • b,?_⟩
    change (x (t • u + d • b), y (t • u + d • b)) = _
    simp only [map_add,map_smul,hx,hy,smul_eq_mul,d,Prod.mk.injEq]
    constructor <;> linarith only [ht]
  have dim : finrank ℝ L.ker = 1 := by
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_prod] at h
    rw [show finrank ℝ (E 3) = 3 by simp [E], finrank_self] at h
    omega
  let V : L.ker := ⟨v,Prod.ext hxv hyv⟩
  let W : L.ker := ⟨w,Prod.ext hxw hyw⟩
  have nv : V ≠ 0 := fun h => hv (congrArg Subtype.val h)
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_ne_zero' V nv).mp dim W
  exact ⟨a,congrArg Subtype.val ha⟩

theorem label_unique (hx : x b = 1/2) (hy : y b = 1/2) (hne : x ≠ y)
    (p : Primitive n) (q : Primitive m)
    (hxn : x (ivec n) = 0) (hyn : y (ivec n) = 0)
    (hxm : x (ivec m) = 0) (hym : y (ivec m) = 0)
    (hzn : 0 < z (ivec n)) (hzm : 0 ≤ z (ivec m)) : n = m := by
  obtain ⟨a,ha⟩ := annihilator_line hx hy hne (primitive_nonzero p) hxn hyn hxm hym
  rcases primitive_scale p q ha with rfl | rfl
  · rw [one_smul] at ha
    exact ivec_inj ha
  · rw [← ha,neg_one_smul,map_neg] at hzm
    exact (hzn.not_ge (neg_nonneg.mp hzm)).elim

#check label_unique
#print axioms label_unique
end Geo
