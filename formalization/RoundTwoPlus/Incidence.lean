import RoundTwo.EField

/-! # Descent to the incidence chart and evaluation at every valid point -/

noncomputable section
namespace RoundTwoPlus

open RoundTwo RoundTwo.Gen PolarVolumes.Incidence

/-- Descent uses the projected algebra from the generic scalar theorem. The chart
variables themselves need not equal the original normalized parameters. -/
theorem descent (k : ℕ) {E : Type} [Field E] [CharZero E]
    [Algebra (Coord (σ k) ℚ) E] [Algebra (K k) E] [IsFractionRing (Coord (σ k) ℚ) E]
    {a : Index k → E × E} {x : E × E} {f : E} (h : EField.Facts k E a x f)
    (F : Polynomial (Params k))
    (ha : Associated (F.map (algebraMap (Params k) (K k))) (minpoly (K k) f)) :
    F.eval₂ (projection (σ k)).toRingHom (regularValue (σ k)) = 0 := by
  have hv : Polynomial.aeval f (F.map (algebraMap (Params k) (K k))) = 0 := by
    obtain ⟨p, hp⟩ := ha.dvd'
    rw [hp, map_mul, minpoly.aeval, zero_mul]
  rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hv
  have hp : (algebraMap (K k) E).comp (algebraMap (Params k) (K k)) =
      (algebraMap (Coord (σ k) ℚ) E).comp (projection (σ k)).toRingHom :=
    RingHom.ext h.projected
  apply IsFractionRing.injective (Coord (σ k) ℚ) E
  rw [Polynomial.hom_eval₂, h.regular, ← hp, map_zero]
  exact hv

/-- Any localized critical point evaluates the same descended identity. This
requires neither a generic open nor a ring map from the parameter fraction field. -/
theorem evaluate (k : ℕ) (F : Polynomial (Params k))
    (hid : F.eval₂ (projection (σ k)).toRingHom (regularValue (σ k)) = 0)
    {L : Type} [Field L] [CharZero L] (a : Index k → L × L) (x : L × L)
    (hx : Clearing.localized (σ k) a 0 x) :
    F.eval₂ (tupleEval ℚ a).toRingHom (Clearing.value (σ k) a 0 x) = 0 := by
  have hc := (Clearing.localized_iff (σ k) a 0 x (Cyclic.rotate_ne k)).mp hx
  let j := (criticalPoints (σ k) ℚ L).symm ⟨(a,x),hc⟩
  have hb : j.toRingHom.comp (projection (σ k)).toRingHom = (tupleEval ℚ a).toRingHom :=
    congrArg AlgHom.toRingHom (base_change (σ k) a x hc)
  have hv : j.toRingHom (regularValue (σ k)) = Clearing.value (σ k) a 0 x :=
    (value_at_point (σ k) a x hc).trans
      (Clearing.value_field (σ k) 0 a x (Cyclic.rotate_ne k) hc).symm
  have h := congrArg j.toRingHom hid
  rw [Polynomial.hom_eval₂, hb, hv, map_zero] at h
  exact h

/-- On the valid locus the scalar is the signed determinant sum divided by two. -/
theorem normalization (k : ℕ) {L : Type} [Field L] [CharZero L]
    (a : Index k → L × L) (x : L × L) (hx : Clearing.localized (σ k) a 0 x) :
    Clearing.value (σ k) a 0 x = PolarVolumes.Fields.twiceArea (σ k) (chart a x) / 2 :=
  Clearing.value_field (σ k) 0 a x (Cyclic.rotate_ne k)
    ((Clearing.localized_iff (σ k) a 0 x (Cyclic.rotate_ne k)).mp hx)

/-- After specializing all coefficients over the rationals, the resulting
univariate polynomial vanishes at the scalar of every valid point over these rows. -/
theorem specializedEvaluate (k : ℕ) (F : Polynomial (Params k))
    (hid : F.eval₂ (projection (σ k)).toRingHom (regularValue (σ k)) = 0)
    (q : Index k → ℚ × ℚ) {L : Type} [Field L] [CharZero L] (x : L × L)
    (hx : Clearing.localized (σ k) (fun i => (((q i).1 : L), ((q i).2 : L))) 0 x) :
    Polynomial.aeval (Clearing.value (σ k) (fun i => (((q i).1 : L), ((q i).2 : L))) 0 x)
      (F.map (tupleEval ℚ q).toRingHom) = 0 := by
  let a : Index k → L × L := fun i => (((q i).1 : L), ((q i).2 : L))
  have hb : (algebraMap ℚ L).comp (tupleEval ℚ q).toRingHom = (tupleEval ℚ a).toRingHom := by
    apply RingHom.ext
    intro p
    have ha : Cyclic.specialize q (algebraMap ℚ L) = a := by
      funext i
      simp [Cyclic.specialize, a]
    change algebraMap ℚ L (tupleEval ℚ q p) = tupleEval ℚ a p
    rw [← ha]
    exact (DIncidence.tuple_map (B := L) q p).symm
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hb]
  exact evaluate k F hid a x hx

end RoundTwoPlus
