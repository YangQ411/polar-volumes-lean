import RoundTwo.DIncidenceTensor
import RoundTwo.ClearingCompatibility

/-! # The projected tensor algebra represents localized solutions over arbitrary test algebras -/
noncomputable section
namespace RoundTwo.DIncidence
open scoped TensorProduct
open PolarVolumes.Incidence PolarVolumes.Fields MvPolynomial Gen

variable {n : ℕ} {k B : Type} [Field k] [CharZero k] [CommRing B] [Algebra ℚ B]

theorem point_coordinates (j : (Coord (σ n) ℚ) →ₐ[ℚ] B) :
    (Clearing.points (σ n) 0 (Cyclic.rotate_ne n) B j).val =
      (mapPair j ∘ (genericPt (σ n)).val.1, mapPair j (genericPt (σ n)).val.2) := by
  let e := Clearing.points (σ n) 0 (Cyclic.rotate_ne n) B
  have h := Clearing.coordinates (σ n) (e j).val.1 0 (e j).val.2 (Cyclic.rotate_ne n) (e j).property
  change mapPair (e.symm (e j)) ∘ (genericPt (σ n)).val.1 = (e j).val.1 ∧
    mapPair (e.symm (e j)) (genericPt (σ n)).val.2 = (e j).val.2 at h
  rw [Equiv.symm_apply_apply] at h
  exact Prod.ext h.1.symm h.2.symm

variable (a : Index n → k × k) [Algebra k B]

theorem tuple_map (p : Params n) :
    tupleEval ℚ (Cyclic.specialize a (algebraMap k B)) p = algebraMap k B (tupleEval ℚ a p) := by
  have he : tupleEval ℚ (Cyclic.specialize a (algebraMap k B)) =
      (algebraMap k B).toRatAlgHom.comp (tupleEval ℚ a) := by
    ext ⟨i,b⟩
    cases b <;> simp [tupleEval,Cyclic.specialize]
  rw [he]
  rfl

/-- Use the module of the specified algebra, even though the same underlying ring
has a default chart localization structure. -/
scoped instance (priority := 9999) projectionModule [Algebra (Params n) (Coord (σ n) ℚ)] :
    Module (Params n) (Coord (σ n) ℚ) := Algebra.toModule

variable [Algebra (Params n) k] [Algebra (Params n) (Coord (σ n) ℚ)]
  (hparam : algebraMap (Params n) k = (tupleEval ℚ a).toRingHom)
  (hproj : algebraMap (Params n) (Coord (σ n) ℚ) = (projection (σ n)).toRingHom)

def coord (f : (k ⊗[Params n] (Coord (σ n) ℚ)) →ₐ[k] B) := mapPair (restrict f) (genericPt (σ n)).val.2

include hparam hproj in
theorem rows (f : (k ⊗[Params n] (Coord (σ n) ℚ)) →ₐ[k] B) :
    mapPair (restrict f) ∘ (genericPt (σ n)).val.1 = Cyclic.specialize a (algebraMap k B) := by
  funext i
  have hx := restrict_base f (X (i,false))
  have hy := restrict_base f (X (i,true))
  rw [hparam,hproj] at hx hy
  simp [projection,tupleEval] at hx hy
  exact Prod.ext hx hy

include hparam hproj in
theorem condition (f : (k ⊗[Params n] (Coord (σ n) ℚ)) →ₐ[k] B) :
    Clearing.localized (σ n) (Cyclic.specialize a (algebraMap k B)) 0 (coord f) := by
  have h := Clearing.map_localized (σ n) _ 0 _ (restrict f) (Cyclic.rotate_ne n)
    (Clearing.localized_generic (σ n) 0 (Cyclic.rotate_ne n))
  rw [rows a hparam hproj f] at h
  exact h

include hparam hproj in
theorem area (f : (k ⊗[Params n] (Coord (σ n) ℚ)) →ₐ[k] B) :
    f (1 ⊗ₜ[Params n] regularValue (σ n)) =
      Clearing.value (σ n) (Cyclic.specialize a (algebraMap k B)) 0 (coord f) := by
  rw [← restrict_apply, Clearing.regular_value (σ n) 0 (Cyclic.rotate_ne n),
    Clearing.value_natural (σ n) _ 0 _ (restrict f) (Cyclic.rotate_ne n)
      (Clearing.localized_generic (σ n) 0 (Cyclic.rotate_ne n)), rows a hparam hproj f]
  rfl

include hparam hproj in
theorem ext_points {f g : (k ⊗[Params n] (Coord (σ n) ℚ)) →ₐ[k] B} (he : coord f = coord g) : f = g := by
  apply restrict_injective
  apply (Clearing.points (σ n) 0 (Cyclic.rotate_ne n) B).injective
  apply Subtype.ext
  rw [point_coordinates, point_coordinates, rows a hparam hproj f, rows a hparam hproj g]
  exact Prod.ext rfl he

include hparam hproj in
theorem realize (x : B × B)
    (hx : Clearing.localized (σ n) (Cyclic.specialize a (algebraMap k B)) 0 x) :
    ∃ f : (k ⊗[Params n] (Coord (σ n) ℚ)) →ₐ[k] B, coord f = x := by
  let b := Cyclic.specialize a (algebraMap k B)
  let j := (Clearing.points (σ n) 0 (Cyclic.rotate_ne n) B).symm ⟨(b,x),hx⟩
  have hb : j.comp (projection (σ n)) = tupleEval ℚ b :=
    Clearing.points_base (σ n) b 0 x (Cyclic.rotate_ne n) hx
  have hh (r : Params n) : j (algebraMap (Params n) (Coord (σ n) ℚ) r) =
      algebraMap k B (algebraMap (Params n) k r) := by
    rw [hproj,hparam]
    exact (DFunLike.congr_fun hb r).trans (tuple_map a r)
  obtain ⟨f,hf⟩ := restrict_lift j hh
  refine ⟨f,?_⟩
  rw [coord,hf]
  exact (Clearing.coordinates (σ n) b 0 x (Cyclic.rotate_ne n) hx).2

def tensorPoints (B : Type) [CommRing B] [Algebra k B] [Algebra ℚ B] :
    ((k ⊗[Params n] (Coord (σ n) ℚ)) →ₐ[k] B) ≃ {x : B × B // Clearing.localized (σ n)
      (Cyclic.specialize a (algebraMap k B)) 0 x} :=
  Equiv.ofBijective (fun f => ⟨coord f,condition a hparam hproj f⟩)
    ⟨fun _ _ he => ext_points a hparam hproj (congrArg Subtype.val he), by
      rintro ⟨x,hx⟩
      obtain ⟨f,hf⟩ := realize a hparam hproj x hx
      exact ⟨f,Subtype.ext hf⟩⟩

theorem natural {C : Type} [CommRing C] [Algebra k C] [Algebra ℚ C]
    (g : B →ₐ[k] C) (f : (k ⊗[Params n] (Coord (σ n) ℚ)) →ₐ[k] B) :
    (tensorPoints a hparam hproj C (g.comp f)).1 =
      (g (tensorPoints a hparam hproj B f).1.1, g (tensorPoints a hparam hproj B f).1.2) := rfl

end RoundTwo.DIncidence
