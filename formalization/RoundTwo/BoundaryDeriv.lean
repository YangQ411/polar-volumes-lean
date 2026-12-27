import RoundTwo.DBase
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section
namespace RoundTwo.Boundary
open MvPolynomial
variable {S T : Type} [CommRing S] [CommRing T] [Algebra ℚ S] [Algebra ℚ T]
    [Algebra S T] [IsScalarTower ℚ S T]

theorem extend_derivation (d : Derivation ℚ S S) [Algebra.FormallyEtale S T] :
    ∃ δ : Derivation ℚ T T, ∀ x, δ (algebraMap S T x) = algebraMap S T (d x) := by
  let f := (Algebra.linearMap S T).comp d.liftKaehlerDifferential
  let g := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ S T).symm
  refine ⟨((f.liftBaseChange T).comp g.toLinearMap).compDer (KaehlerDifferential.D ℚ T), ?_⟩
  intro x
  change f.liftBaseChange T (g (KaehlerDifferential.D ℚ T (algebraMap S T x))) = _
  rw [show g _ = _ from KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap ℚ S T x,
    LinearMap.liftBaseChange_one_tmul]
  simp [f]

open Gen
open scoped nonZeroDivisors

variable {n : ℕ} {k : Type} [Field k] [CharZero k] [Algebra (K n) k]
  [Algebra.IsSeparable (K n) k]

theorem coordinate_derivative (s : Index n × Bool) :
    ∃ δ : Derivation ℚ k k, ∀ t : Index n × Bool,
      δ (algebraMap (K n) k (algebraMap (Params n) (K n) (X t))) =
        if t = s then (1 : k) else 0 := by
  let d := pderiv s (R := ℚ)
  let : Algebra.FormallyEtale (Params n) (K n) :=
    Algebra.FormallyEtale.of_isLocalization (Params n)⁰
  let : Algebra.FormallyEtale (K n) k := Algebra.FormallyEtale.of_isSeparable _ _
  obtain ⟨d',hd'⟩ := extend_derivation (T := K n) d
  obtain ⟨δ,hδ⟩ := extend_derivation (T := k) d'
  refine ⟨δ, fun t => ?_⟩
  rw [hδ,hd']
  by_cases he : t = s
  · subst t
    simp [d]
  · rw [ite_eq_right he, show d (X t) = 0 from pderiv_X_of_ne he, map_zero,map_zero]

theorem directional_derivative (o : Index n) (u v : k) :
    ∃ δ : Derivation ℚ k k, ∀ i b,
      δ (algebraMap (K n) k (algebraMap (Params n) (K n) (X (i,b)))) =
        if i = o then if b then v else u else 0 := by
  obtain ⟨dx,hx⟩ := coordinate_derivative (k := k) (o,false)
  obtain ⟨dy,hy⟩ := coordinate_derivative (k := k) (o,true)
  refine ⟨u • dx + v • dy, ?_⟩
  intro i b
  let p := algebraMap (K n) k (algebraMap (Params n) (K n) (X (i,b)))
  change u * dx p + v * dy p = _
  by_cases hi : i = o <;> cases b <;> simp [hx,hy,p,hi]

end RoundTwo.Boundary
