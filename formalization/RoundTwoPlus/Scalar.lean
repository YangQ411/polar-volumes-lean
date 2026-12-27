import RoundTwo.Scalar
import RoundTwoPlus.Primitive
import RoundTwoPlus.Incidence

/-! The primitive polynomial and the projected generic scalar use one and the same algebra. -/
noncomputable section
namespace RoundTwoPlus
open RoundTwo RoundTwo.Gen PolarVolumes.Incidence PolarVolumes.Fields PolarVolumes.GenericFiber
open scoped RoundTwo.DIncidence

/-- The generic point and both coefficient maps from the historical R7 theorem. -/
def Projected (k : ℕ) (F : Polynomial (Params k)) : Prop :=
  let T := Coord (σ k) ℚ
  let _ : IsDomain T := (incidenceIrreducibility k ℚ).1
  let _ : CharZero T := charZero_of_injective_algebraMap (algebraMap ℚ T).injective
  let E := FractionRing T
  let g := IsScalarTower.toAlgHom ℚ T E
  let x := mapPair g (genericPt (σ k)).val.2
  let a := mapPair g ∘ (genericPt (σ k)).val.1
  let f := twiceArea (σ k) (chart a x) / 2
  ∃ (_ : Algebra (K k) E), EField.Facts k E a x f ∧
    Associated (F.map (algebraMap (Params k) (K k))) (minpoly (K k) f)

/-- All specializations are taken on the parameter ring, after descent. -/
structure Relation (k : ℕ) (F : Polynomial (Params k)) : Prop where
  primitive : F.IsPrimitive
  positive : 0 < F.natDegree
  degree : F.natDegree = budget (k+3)
  lead : F.leadingCoeff ≠ 0
  irreducible : Irreducible (F.map (algebraMap (Params k) (K k)))
  projected : Projected k F
  identity : F.eval₂ (projection (σ k)).toRingHom (regularValue (σ k)) = 0
  valid : ∀ {L : Type} [Field L] [CharZero L] (a : Index k → L × L) (x : L × L),
    Clearing.localized (σ k) a 0 x →
    F.eval₂ (tupleEval ℚ a).toRingHom (Clearing.value (σ k) a 0 x) = 0

set_option maxHeartbeats 5000000 in
theorem scalar (k : ℕ) : ∃ F : Polynomial (Params k), Relation k F := by
  let T := Coord (σ k) ℚ
  let _ : IsDomain T := (incidenceIrreducibility k ℚ).1
  let _ : CharZero T := charZero_of_injective_algebraMap (algebraMap ℚ T).injective
  let E := FractionRing T
  let g := IsScalarTower.toAlgHom ℚ T E
  let x := mapPair g (genericPt (σ k)).val.2
  let a := mapPair g ∘ (genericPt (σ k)).val.1
  let f := twiceArea (σ k) (chart a x) / 2
  have h : ∃ (_ : Algebra (K k) E), EField.Facts k E a x f := RoundTwo.Scalar.R7_SCALAR k
  obtain ⟨alg, facts⟩ := h
  obtain ⟨F, hp, hpos, hd, hl, hi, hassoc⟩ :=
    primitiveLift k (minpoly (K k) f) (minpoly.irreducible facts.algebraic.isIntegral)
      facts.minpolyDegree
  have hid := descent k facts F hassoc
  refine ⟨F, hp, hpos, hd, hl, hi, ?_, hid, ?_⟩
  · exact ⟨alg, facts, hassoc⟩
  · intro L _ _ b y hy
    exact evaluate k F hid b y hy

end RoundTwoPlus
