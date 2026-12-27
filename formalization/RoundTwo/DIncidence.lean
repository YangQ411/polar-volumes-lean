import RoundTwo.DIncidencePoints
import RoundTwo.ValidPoints

/-! # Identification of the full critical localization with the projected fibre -/
noncomputable section
namespace RoundTwo.DIncidence
open scoped TensorProduct
open PolarVolumes.Incidence PolarVolumes.Fields Gen

variable {n : ℕ} {k : Type} [Field k] [CharZero k]
  (a : Index n → k × k) [Algebra (Params n) k]
  (hparam : algebraMap (Params n) k = (tupleEval ℚ a).toRingHom)

section

variable [Algebra (Params n) (Coord (σ n) ℚ)]
  (hproj : algebraMap (Params n) (Coord (σ n) ℚ) = (projection (σ n)).toRingHom)

include hparam hproj in
theorem iso :
    ∃ e : Valid a ≃ₐ[k] (k ⊗[Params n] (Coord (σ n) ℚ)), (e (ValidPoints.coord a 0),e (ValidPoints.coord a 1)) =
      (1 ⊗ₜ[Params n] (genericPt (σ n)).val.2.1,1 ⊗ₜ[Params n] (genericPt (σ n)).val.2.2) := by
  let _ : Algebra ℚ (k ⊗[Params n] (Coord (σ n) ℚ)) :=
    ((algebraMap k (k ⊗[Params n] (Coord (σ n) ℚ))).comp (algebraMap ℚ k)).toAlgebra
  let _ : Algebra ℚ (Valid a) := ((algebraMap k (Valid a)).comp (algebraMap ℚ k)).toAlgebra
  let f := (ValidPoints.points a (k ⊗[Params n] (Coord (σ n) ℚ))).symm
    (tensorPoints a hparam hproj (k ⊗[Params n] (Coord (σ n) ℚ))
      (AlgHom.id k (k ⊗[Params n] (Coord (σ n) ℚ))))
  let g := (tensorPoints a hparam hproj (Valid a)).symm
    (ValidPoints.points a (Valid a) (AlgHom.id k (Valid a)))
  have hf : ValidPoints.xy a f = coord (AlgHom.id k (k ⊗[Params n] (Coord (σ n) ℚ))) :=
    congrArg Subtype.val ((ValidPoints.points a (k ⊗[Params n] (Coord (σ n) ℚ))).apply_symm_apply _)
  have hg : coord g = ValidPoints.xy a (AlgHom.id k (Valid a)) :=
    congrArg Subtype.val ((tensorPoints a hparam hproj (Valid a)).apply_symm_apply _)
  have hfg : f.comp g = AlgHom.id k (k ⊗[Params n] (Coord (σ n) ℚ)) := by
    apply ext_points a hparam hproj
    change (f (coord g).1, f (coord g).2) = _
    rw [hg]
    exact hf
  have hgf : g.comp f = AlgHom.id k (Valid a) := by
    apply ValidPoints.ext_points
    change (g (ValidPoints.xy a f).1, g (ValidPoints.xy a f).2) = _
    rw [hf]
    exact hg
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf,hf⟩

include hparam hproj in
theorem compatible [Algebra ℚ (Valid a)] :
    ∃ e : Valid a ≃ₐ[k] (k ⊗[Params n] (Coord (σ n) ℚ)), (e (ValidPoints.coord a 0),e (ValidPoints.coord a 1)) =
      (1 ⊗ₜ[Params n] (genericPt (σ n)).val.2.1,1 ⊗ₜ[Params n] (genericPt (σ n)).val.2.2) ∧
      e (Clearing.value (σ n) (Cyclic.specialize a (algebraMap k (Valid a))) 0
        (ValidPoints.coord a 0,ValidPoints.coord a 1)) =
          1 ⊗ₜ[Params n] regularValue (σ n) := by
  obtain ⟨e,he⟩ := iso a hparam hproj
  refine ⟨e,he,?_⟩
  have h : coord e.symm.toAlgHom = (ValidPoints.coord a 0,ValidPoints.coord a 1) := by
    change (e.symm (1 ⊗ₜ[Params n] (genericPt (σ n)).val.2.1),
      e.symm (1 ⊗ₜ[Params n] (genericPt (σ n)).val.2.2)) = _
    rw [← (Prod.mk.inj he).1, ← (Prod.mk.inj he).2]
    simp
  have hv := area a hparam hproj e.symm.toAlgHom
  rw [h] at hv
  rw [← hv]
  exact e.apply_symm_apply _

end

include hparam in
theorem equivalence :
    letI : Algebra (Params n) (Coord (σ n) ℚ) := (projection (σ n)).toRingHom.toAlgebra
    Nonempty (Valid a ≃ₐ[k] (k ⊗[Params n] (Coord (σ n) ℚ))) := by
  let _ : Algebra (Params n) (Coord (σ n) ℚ) := (projection (σ n)).toRingHom.toAlgebra
  exact ⟨(iso a hparam rfl).choose⟩

end RoundTwo.DIncidence
