import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.CommSq
open CategoryTheory Limits AlgebraicTopology HomologicalComplex
open scoped Simplicial
noncomputable section
namespace Fwd.Small
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 200000
abbrev M := ModuleCat.{0} ℚ
abbrev K := ChainComplex M ℕ
variable {I A B D X : K}
def signed (n : ℕ) (f : I ⟶ A) (g : I ⟶ B) :
    I.homology n →ₗ[ℚ] A.homology n × B.homology n :=
  (homologyMap f n).hom.prod (-(homologyMap g n).hom)
def plus (n : ℕ) (j : A ⟶ X) (k : B ⟶ X) :
    A.homology n × B.homology n →ₗ[ℚ] X.homology n :=
  (homologyMap j n).hom.coprod (homologyMap k n).hom

theorem short {f : I ⟶ A} {g : I ⟶ B} {j : A ⟶ D} {k : B ⟶ D}
    (h : IsPushout f g j k) [hf : Mono f] : h.shortComplex.ShortExact := by
  refine { exact := ShortComplex.exact_of_g_is_cokernel h.shortComplex h.isColimitCokernelCofork
           mono_f := ?_, epi_g := h.epi_shortComplex_g }
  apply mono_of_mono_fac (biprod.lift_fst f (-g))

def unpack (A B : K) (n : ℕ) :
    (A ⊞ B).homology n ≃ₗ[ℚ] A.homology n × B.homology n where
  toLinearMap := (homologyMap (biprod.fst : A ⊞ B ⟶ A) n).hom.prod (homologyMap (biprod.snd : A ⊞ B ⟶ B) n).hom
  invFun := plus n biprod.inl biprod.inr
  left_inv := by
    intro x
    change (homologyMap (biprod.fst : A ⊞ B ⟶ A) n ≫ homologyMap (biprod.inl : A ⟶ A ⊞ B) n).hom x +
      (homologyMap (biprod.snd : A ⊞ B ⟶ B) n ≫ homologyMap (biprod.inr : B ⟶ A ⊞ B) n).hom x = x
    change ((homologyMap (biprod.fst : A ⊞ B ⟶ A) n ≫ homologyMap (biprod.inl : A ⟶ A ⊞ B) n) +
      (homologyMap (biprod.snd : A ⊞ B ⟶ B) n ≫ homologyMap (biprod.inr : B ⟶ A ⊞ B) n)).hom x = x
    rw [← homologyMap_comp,← homologyMap_comp,← homologyMap_add,
      biprod.total, homologyMap_id]
    rfl
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · change (homologyMap (biprod.fst : A ⊞ B ⟶ A) n).hom
        ((homologyMap (biprod.inl : A ⟶ A ⊞ B) n).hom x + (homologyMap (biprod.inr : B ⟶ A ⊞ B) n).hom y) = x
      rw [map_add, ← LinearMap.comp_apply,← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        ← ModuleCat.hom_comp, ← homologyMap_comp,← homologyMap_comp]
      simp
    · change (homologyMap (biprod.snd : A ⊞ B ⟶ B) n).hom
        ((homologyMap (biprod.inl : A ⟶ A ⊞ B) n).hom x + (homologyMap (biprod.inr : B ⟶ A ⊞ B) n).hom y) = y
      rw [map_add, ← LinearMap.comp_apply,← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        ← ModuleCat.hom_comp, ← homologyMap_comp,← homologyMap_comp]
      simp

abbrev R := ModuleCat.of ℚ ℚ
theorem preserve : PreservesColimitsOfShape WalkingSpan ((SSet.chainComplexFunctor.{0} M).obj R) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape WalkingSpan
    ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj (.op ⦋n⦌) ⋙ sigmaConst.obj R)
  infer_instance

theorem lift_apply (n : ℕ) (f : I ⟶ A) (g : I ⟶ B) (x : I.homology n) :
    unpack A B n ((homologyMap (biprod.lift f (-g)) n).hom x) = signed n f g x := by
  apply Prod.ext
  · change (homologyMap (biprod.lift f (-g)) n ≫
      homologyMap (biprod.fst : A ⊞ B ⟶ A) n).hom x = _
    rw [← homologyMap_comp, biprod.lift_fst]
    rfl
  · change (homologyMap (biprod.lift f (-g)) n ≫
      homologyMap (biprod.snd : A ⊞ B ⟶ B) n).hom x = _
    rw [← homologyMap_comp, biprod.lift_snd, homologyMap_neg, ModuleCat.hom_neg]
    rfl

theorem desc_apply (n : ℕ) (j : A ⟶ D) (k : B ⟶ D) (e : HomotopyEquiv D X)
    (x : (A ⊞ B).homology n) :
    (e.toHomologyIso n).toLinearEquiv ((homologyMap (biprod.desc j k) n).hom x) =
      plus n (j ≫ e.hom) (k ≫ e.hom) (unpack A B n x) := by
  change (homologyMap (biprod.desc j k) n ≫ homologyMap e.hom n).hom x =
    ((homologyMap (biprod.fst : A ⊞ B ⟶ A) n ≫ homologyMap (j ≫ e.hom) n) +
    (homologyMap (biprod.snd : A ⊞ B ⟶ B) n ≫ homologyMap (k ≫ e.hom) n)).hom x
  simp only [← homologyMap_comp, ← homologyMap_add]
  have w : biprod.desc j k ≫ e.hom =
      biprod.fst ≫ j ≫ e.hom + biprod.snd ≫ k ≫ e.hom := by
    apply biprod.hom_ext' <;> simp
  rw [w]

theorem transport {U V W U' V' W' : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U'] [AddCommGroup V']
    [AddCommGroup W'] [Module ℚ U] [Module ℚ V] [Module ℚ W] [Module ℚ U'] [Module ℚ V']
    [Module ℚ W'] {f : U →ₗ[ℚ] V} {g : V →ₗ[ℚ] W} {f' : U' →ₗ[ℚ] V'} {g' : V' →ₗ[ℚ] W'}
    (a : U ≃ₗ[ℚ] U') (b : V ≃ₗ[ℚ] V') (c : W ≃ₗ[ℚ] W')
    (h : LinearMap.range f = LinearMap.ker g)
    (p : ∀ x, b (f x) = f' (a x)) (q : ∀ x, c (g x) = g' (b x)) :
    LinearMap.range f' = LinearMap.ker g' := by
  ext y
  obtain ⟨x,rfl⟩ := b.surjective y
  rw [LinearMap.mem_ker,← q,map_eq_zero_iff _ c.injective,← LinearMap.mem_ker,← h]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨v,rfl⟩ := a.surjective u
    exact ⟨v,b.injective ((p v).trans hu)⟩
  · rintro ⟨u,rfl⟩
    exact ⟨a u,(p u).symm⟩

theorem exactness {f : I ⟶ A} {g : I ⟶ B} {j : A ⟶ D} {k : B ⟶ D}
    (h : IsPushout f g j k) [Mono f] (e : HomotopyEquiv D X) (n : ℕ) :
    ∃ δ : X.homology (n+1) →ₗ[ℚ] I.homology n,
      LinearMap.ker δ = LinearMap.range (homologyMap (j ≫ e.hom) (n+1)).hom ⊔
        LinearMap.range (homologyMap (k ≫ e.hom) (n+1)).hom ∧
      LinearMap.range δ = LinearMap.ker (signed n f g) ∧
      ∀ t, LinearMap.range (signed t f g) = LinearMap.ker (plus t (j ≫ e.hom) (k ≫ e.hom)) := by
  let s := short h
  let d := (s.δ (n+1) n rfl).hom
  let l := (e.toHomologyIso (n+1)).toLinearEquiv
  let δ := d.comp l.symm.toLinearMap
  have eq (x : D.homology (n+1)) : d x = δ (l x) := by exact congrArg d (l.symm_apply_apply x).symm
  refine ⟨δ,?_,?_,fun t => ?_⟩
  · rw [← LinearMap.range_coprod]
    exact (transport (unpack A B (n+1)) l (LinearEquiv.refl ℚ _)
      (s.homology_exact₃ (n+1) n rfl).moduleCat_range_eq_ker
      (desc_apply _ j k e) eq).symm
  · exact transport l (LinearEquiv.refl ℚ _) (unpack A B n)
      (s.homology_exact₁ (n+1) n rfl).moduleCat_range_eq_ker
      eq (lift_apply n f g)
  · exact transport (LinearEquiv.refl ℚ _) (unpack A B t) (e.toHomologyIso t).toLinearEquiv
      (s.homology_exact₂ t).moduleCat_range_eq_ker
      (lift_apply t f g) (desc_apply t j k e)


section
variable {U V W T : SSet.{0}} (f : U ⟶ V) (g : U ⟶ W) (j : V ⟶ T) (k : W ⟶ T)
  (D' : T.Subcomplex)
open SSet.Subcomplex
theorem rangePush [Mono (f ≫ j)] [Mono j] [Mono k] (comm : f ≫ j = g ≫ k)
    (sq : BicartSq (range (f ≫ j)) (range j) (range k) D') :
    IsPushout f g (lift j sq.le₂₄) (lift k sq.le₃₄) := by
  apply sq.isPushout.of_iso (asIso (toRange (f ≫ j))).symm (asIso (toRange j)).symm
    (asIso (toRange k)).symm (Iso.refl _)
  · rw [← cancel_mono j, Category.assoc, Category.assoc]
    have a (V' W' : SSet.{0}) (u : V' ⟶ W') [Mono u] :
        (asIso (toRange u)).symm.hom ≫ u = (range u).ι := by
      rw [← Iso.eq_inv_comp]; rfl
    rw [a, a, homOfLE_ι]
  · rw [← cancel_mono k, Category.assoc, Category.assoc, ← comm]
    have a (V' W' : SSet.{0}) (u : V' ⟶ W') [Mono u] :
        (asIso (toRange u)).symm.hom ≫ u = (range u).ι := by
      rw [← Iso.eq_inv_comp]; rfl
    rw [a, a, homOfLE_ι]
  · rw [Iso.refl_hom, Category.comp_id, ← cancel_mono D'.ι,
      homOfLE_ι, Category.assoc, lift_ι]
    change _ = (asIso (toRange j)).inv ≫ _
    rw [Iso.eq_inv_comp, asIso_hom, toRange_ι]
  · rw [Iso.refl_hom, Category.comp_id, ← cancel_mono D'.ι,
      homOfLE_ι, Category.assoc, lift_ι]
    change _ = (asIso (toRange k)).inv ≫ _
    rw [Iso.eq_inv_comp, asIso_hom, toRange_ι]

abbrev C : SSet.{0} ⥤ K := (SSet.chainComplexFunctor.{0} M).obj R

theorem ssetExact [Mono (f ≫ j)] [Mono j] [Mono k] (comm : f ≫ j = g ≫ k)
    (sq : BicartSq (range (f ≫ j)) (range j) (range k) D')
    [Mono (C.map f)] (e : HomotopyEquiv (C.obj D'.toSSet) (C.obj T)) (he : e.hom = C.map D'.ι)
    (n : ℕ) :
    ∃ δ : (C.obj T).homology (n+1) →ₗ[ℚ] (C.obj U).homology n,
      LinearMap.ker δ = LinearMap.range (homologyMap (C.map j) (n+1)).hom ⊔
        LinearMap.range (homologyMap (C.map k) (n+1)).hom ∧
      LinearMap.range δ = LinearMap.ker (signed n (C.map f) (C.map g)) ∧
      ∀ t, LinearMap.range (signed t (C.map f) (C.map g)) =
        LinearMap.ker (plus t (C.map j) (C.map k)) := by
  let _ : PreservesColimitsOfShape WalkingSpan C := preserve
  have pp := (rangePush f g j k D' comm sq).map C
  have hl : C.map (lift j sq.le₂₄) ≫ e.hom = C.map j := by rw [he,← C.map_comp,lift_ι]
  have hr : C.map (lift k sq.le₃₄) ≫ e.hom = C.map k := by rw [he,← C.map_comp,lift_ι]
  simpa only [hl,hr] using exactness pp e n

#check ssetExact
#print axioms ssetExact
end
#check Fwd.Small.exactness
#print axioms Fwd.Small.exactness
#check Fwd.Small.rangePush
#print axioms Fwd.Small.rangePush
end Fwd.Small
