import WeightsCharacters

noncomputable section
open Real Module Submodule P2B
namespace P3A

/-- Simultaneous integral, real and compact group coordinates. The first circle
is the complementary direction. The two stabilizer circles act by positive rotations. -/
structure Splitting (H : Subgroup T) (S : Submodule ℝ (E 3)) where
  e : H ≃ₜ* T2
  F : S ≃ₗ[ℝ] E 2
  w : Z 3
  U : (ℤ × Z 2) ≃ₗ[ℤ] Z 3
  A : (ℝ × E 2) ≃ₗ[ℝ] E 3
  Q : (Circle × T2) ≃ₜ* T
  real_eq : ∀ t x, A (t,x) = t • ivec w + (F.symm x : E 3)
  lattice_eq : ∀ (m : ℤ) y, A (m,ivec y) = ivec (U (m,y))
  split_eq : ∀ t x, Q (t,x) = loop3 w t * (e.symm x).val
  exp_eq : ∀ t x, Q (Circle.exp t,expV x) = expV (A (t,x))
  primitive : Primitive w

variable {H : Subgroup T} {S : Submodule ℝ (E 3)}

theorem Splitting.axis_primitive (B : Splitting H S) (i : Fin 2) :
    Primitive (B.U (0,coordZ i)) ∧
    ∀ t, (axis B.e i (Circle.exp t)).val = wind (B.U (0,coordZ i)) t :=
  primitiveAxes B.e B.Q B.U B.A B.lattice_eq B.exp_eq
    (fun u => by rw [B.split_eq,map_one,one_mul]) i

theorem Splitting.inStabilizer (B : Splitting H S) (t : Circle) (x : T2) :
    B.Q (t,x) ∈ H ↔ t = 1 := by
  constructor
  · intro h
    let u : H := ⟨_,h⟩
    have eq : B.Q (1,B.e u) = B.Q (t,x) := by
      rw [B.split_eq, map_one, one_mul, B.e.symm_apply_apply]
    exact congrArg Prod.fst (B.Q.injective eq.symm)
  · rintro rfl
    rw [B.split_eq,map_one,one_mul]
    exact (B.e.symm x).property

theorem Splitting.realAxis (B : Splitting H S) (i : Fin 2) :
    ivec (B.U (0,coordZ i)) = (B.F.symm (ivec (coordZ i)) : E 3) := by
  rw [← B.lattice_eq,B.real_eq,Int.cast_zero,zero_smul,zero_add]

theorem Splitting.primitiveRotation (B : Splitting H S) (i : Fin 2) (t : ℝ) (j : Fin 2) :
    B.e (axis B.e i (Circle.exp t)) j = if j = i then Circle.exp t else 1 := by
  rw [axis_image]
  by_cases eq : j = i <;> simp [eq]

theorem fromUnitary {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompactSpace H] (D : H → W ≃ₗᵢ[ℂ] W)
    (mult : ∀ h k x, D (h*k) x = D h (D k x))
    (cont : ∀ x, Continuous (fun h => D h x))
    (dim : finrank ℂ W = 2) (faith : ∀ h, (∀ x, D h x = x) → h = 1)
    (hd : finrank ℝ S = 2) (incl : ∀ x : S, expV (x : E 3) ∈ H) :
    ConnectedSpace H ∧ ∃ (L : Submodule ℂ W) (B : Splitting H S),
      finrank ℂ L = 1 ∧ finrank ℂ Lᗮ = 1 ∧
      (∀ h x, x ∈ L → D h x = (B.e h 0 : ℂ) • x) ∧
      (∀ h x, x ∈ Lᗮ → D h x = (B.e h 1 : ℂ) • x) := by
  obtain ⟨L,χ,d₁,d₂,hc,hi,h₁,h₂⟩ := diagonal D mult cont dim faith
  obtain ⟨F,_,_,eq,per⟩ := fullImage χ S hc hi hd incl
  obtain ⟨e,he,hconn⟩ := weightEquiv χ S hc hi hd incl
  have link (x : E 2) : (e.symm (expV x)).val = expV (F.symm x : E 3) := by
    have eq' : e.symm (expV x) = tor S incl (F.symm x) := by
      apply e.injective
      rw [e.apply_symm_apply,he,eq,F.apply_symm_apply]
    exact congrArg Subtype.val eq'
  obtain ⟨w,U,A,hA,hU⟩ := splitLattice S F per
  obtain ⟨Q,sq,hq,prim⟩ := splitGlobal S F e link w U A hA hU
  refine ⟨hconn,L,⟨e,F,w,U,A,Q,hA,hU,sq,hq,prim⟩,d₁,d₂,?_,?_⟩
  · intro h x hx
    change D h x = (e h 0 : ℂ) • x
    rw [he,h₁ h x hx]
  · intro h x hx
    change D h x = (e h 1 : ℂ) • x
    rw [he,h₂ h x hx]

#check fromUnitary
#print axioms fromUnitary
#check Splitting.axis_primitive
#print axioms Splitting.axis_primitive
#check Splitting.inStabilizer
#print axioms Splitting.inStabilizer
#check Splitting.realAxis
#print axioms Splitting.realAxis
#check Splitting.primitiveRotation
#print axioms Splitting.primitiveRotation
end P3A