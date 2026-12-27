import Results.GenericValue
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
open scoped TensorProduct nonZeroDivisors
open PolarVolumes.GenericFiber IntermediateField
noncomputable section
namespace PolarVolumes.Specialization

variable (K E : Type) [Field K] [Field E] [Algebra K E]
  (R T : Type) [CommRing R] [CommRing T] [Algebra R T]

section Clear
variable [Algebra R K] [Algebra R E] [Algebra T E]
  [IsScalarTower R T E] [IsScalarTower R K E]
  [IsFractionRing R K] [IsFractionRing T E] [IsDomain R]

/-- Clear a base denominator without localizing at a source element. -/
theorem clear_generator [FiniteDimensional K E] (f : T)
    (h : K⟮algebraMap T E f⟯ = ⊤) (t : T) :
    ∃ r : R, r ≠ 0 ∧ r • t ∈ Algebra.adjoin R ({f} : Set T) := by
  let B := Algebra.adjoin R ({f} : Set T)
  let j := algebraMap T E
  have clear (z : E) (hz : z ∈ Algebra.adjoin K ({j f} : Set E)) :
      ∃ r : R, r ≠ 0 ∧ ∃ b ∈ B, algebraMap R E r * z = j b := by
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact ⟨1,one_ne_zero,f,Algebra.subset_adjoin (by simp),by simp⟩
    | algebraMap k =>
      obtain ⟨⟨p,s⟩,he⟩ := IsLocalization.surj R⁰ k
      refine ⟨s, nonZeroDivisors.ne_zero s.property, algebraMap R T p, B.algebraMap_mem p, ?_⟩
      change k * algebraMap R K s = algebraMap R K p at he
      rw [IsScalarTower.algebraMap_apply R K E, mul_comm, ← map_mul,he,
        ← IsScalarTower.algebraMap_apply R K E, IsScalarTower.algebraMap_apply R T E]
    | add x y _ _ hx hy =>
      obtain ⟨r,hr,u,hu,eu⟩ := hx
      obtain ⟨s,hs,v,hv,ev⟩ := hy
      refine ⟨r*s,mul_ne_zero hr hs,algebraMap R T s * u + algebraMap R T r * v,
        B.add_mem (B.mul_mem (B.algebraMap_mem _) hu) (B.mul_mem (B.algebraMap_mem _) hv),?_⟩
      rw [map_add,map_mul,map_mul,map_mul,←eu,←ev]
      unfold j
      rw [← IsScalarTower.algebraMap_apply R T E, ← IsScalarTower.algebraMap_apply R T E]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨r,hr,u,hu,eu⟩ := hx
      obtain ⟨s,hs,v,hv,ev⟩ := hy
      refine ⟨r*s,mul_ne_zero hr hs,u*v,B.mul_mem hu hv,?_⟩
      rw [map_mul,map_mul,←eu,←ev]
      ring
  have hmem : j t ∈ Algebra.adjoin K ({j f} : Set E) := by
    rw [← IntermediateField.adjoin_toSubalgebra]
    exact h.ge mem_top
  obtain ⟨r,hr,b,hb,he⟩ := clear _ hmem
  have heq : r • t = b := by
    apply IsFractionRing.injective T E
    rw [Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply R T E]
    exact he
  exact ⟨r,hr,heq.symm ▸ hb⟩
end Clear

/-- A single denominator controls every element of T. Its power may depend on the element. -/
def Clears (f : T) (g : R) : Prop :=
  ∀ t : T, ∃ n : ℕ, g^n • t ∈ Algebra.adjoin R ({f} : Set T)

theorem clears_of_generators (f : T) (g : R) (s : Finset T)
    (hs : Algebra.adjoin R (s : Set T) = ⊤)
    (hs' : ∀ x ∈ s, ∃ r : R, r ∣ g ∧ r • x ∈ Algebra.adjoin R ({f} : Set T)) :
    Clears R T f g := by
  let B := Algebra.adjoin R ({f} : Set T)
  intro t
  have ht : t ∈ Algebra.adjoin R (s : Set T) := by rw [hs]; trivial
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨r,⟨d,hd⟩,hr⟩ := hs' x hx
    refine ⟨1,?_⟩
    rw [pow_one,hd,mul_comm,mul_smul]
    exact B.smul_mem hr d
  | algebraMap r => exact ⟨0,by rw [pow_zero,one_smul]; exact B.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    refine ⟨m+n,?_⟩
    rw [smul_add,pow_add]
    apply B.add_mem
    · rw [mul_comm,mul_smul]
      exact B.smul_mem hm _
    · rw [mul_smul]
      exact B.smul_mem hn _
  | mul x y _ _ hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    refine ⟨m+n,?_⟩
    rw [pow_add,mul_smul,← mul_smul_comm,← smul_mul_assoc]
    exact B.mul_mem hm hn

theorem separates (f : T) (g : R) (h : Clears R T f g)
    {Ω : Type} [Field Ω] (φ ψ : T →+* Ω)
    (he : ∀ r : R, φ (algebraMap R T r) = ψ (algebraMap R T r))
    (hg : φ (algebraMap R T g) ≠ 0) (hf : φ f = ψ f) : φ = ψ := by
  have eq (x : T) (hx : x ∈ Algebra.adjoin R ({f} : Set T)) : φ x = ψ x := by
    induction hx using Algebra.adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff] at hy; exact hy.symm ▸ hf
    | algebraMap r => exact he r
    | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
    | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]
  ext t
  obtain ⟨n,hn⟩ := h t
  have e := eq _ hn
  rw [Algebra.smul_def,map_mul,map_mul,←he,map_pow,map_pow] at e
  exact mul_left_cancel₀ (pow_ne_zero _ hg) e
theorem images_mem (f : T) (g : R) (h : Clears R T f g)
    {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (φ : T →+* Ω) (B : IntermediateField k Ω) (hf : φ f ∈ B)
    (base : ∀ r : R, φ (algebraMap R T r) ∈ B)
    (hg : φ (algebraMap R T g) ≠ 0) (t : T) : φ t ∈ B := by
  have mem (t : T) (ht : t ∈ Algebra.adjoin R ({f} : Set T)) : φ t ∈ B := by
    induction ht using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst y
      exact hf
    | algebraMap r => exact base r
    | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact B.mul_mem hx hy
  obtain ⟨n,hn⟩ := h t
  have eh := mem _ hn
  rw [Algebra.smul_def,map_mul] at eh
  have ne : φ (algebraMap R T (g^n)) ≠ 0 := by
    rw [map_pow,map_pow]
    exact pow_ne_zero n hg
  have d := B.div_mem eh (base (g^n))
  rwa [mul_div_cancel_left₀ _ ne] at d


/-- The assertion concerns the residue field at every prime, including
nonclosed points. The ground field is that of the contracted prime. -/
def ResidueGenerated (f : T) (P : Ideal T) [P.IsPrime] : Prop :=
  let p := P.comap (algebraMap R T)
  let _ := (Ideal.ResidueField.map p P (algebraMap R T) rfl).toAlgebra
  adjoin p.ResidueField ({algebraMap T P.ResidueField f} : Set P.ResidueField) = ⊤

theorem residue_generated (f : T) (g : R) (h : Clears R T f g)
    (P : Ideal T) [P.IsPrime] (hg : algebraMap R T g ∉ P) :
    ResidueGenerated R T f P := by
  let p := P.comap (algebraMap R T)
  let _ := (Ideal.ResidueField.map p P (algebraMap R T) rfl).toAlgebra
  let φ := algebraMap T P.ResidueField
  let B := adjoin p.ResidueField ({φ f} : Set P.ResidueField)
  have base (r : R) : φ (algebraMap R T r) ∈ B := by
    unfold φ
    rw [← Ideal.ResidueField.map_algebraMap p P (algebraMap R T) rfl]
    exact B.algebraMap_mem (algebraMap R p.ResidueField r)
  have all := images_mem R T f g h φ B (mem_adjoin_simple_self _ _) base
    (mt Ideal.algebraMap_residueField_eq_zero.mp hg)
  change B = ⊤
  apply top_unique
  intro w _
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (T ⧸ P) w
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact B.div_mem (all x) (all y)

/-- The localized algebra is generated by the single regular function f. -/
theorem monogenic (f : T) (g : R) (h : Clears R T f g) :
    Algebra.adjoin (Localization.Away g)
      ({(1 : Localization.Away g) ⊗ₜ[R] f} : Set (Localization.Away g ⊗[R] T)) = ⊤ := by
  let L := Localization.Away g
  let j : T →ₐ[R] (L ⊗[R] T) := Algebra.TensorProduct.includeRight
  let B := Algebra.adjoin L ({j f} : Set (L ⊗[R] T))
  have mem (t : T) (ht : t ∈ Algebra.adjoin R ({f} : Set T)) : j t ∈ B := by
    induction ht using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst y
      exact Algebra.subset_adjoin (by simp)
    | algebraMap r =>
      rw [j.commutes,IsScalarTower.algebraMap_apply R L _]
      exact B.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact B.mul_mem hx hy
  have all (t : T) : j t ∈ B := by
    obtain ⟨n,hn⟩ := h t
    have hm := mem _ hn
    rw [map_smul, ← IsScalarTower.algebraMap_smul L] at hm
    have hu : IsUnit (algebraMap R L (g^n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := L) g).pow n
    have hh := B.smul_mem hm (↑(hu.unit⁻¹) : L)
    have hc : (↑(hu.unit⁻¹) : L) * algebraMap R L (g^n) = 1 := Units.inv_mul hu.unit
    rwa [smul_smul, hc, one_smul] at hh
  change B = ⊤
  apply top_unique
  intro w hw
  clear hw
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    simpa only [j, Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one] using B.smul_mem (all b) a
  | add x y hx hy => exact B.add_mem hx hy

/-- Simultaneous finite étaleness, generation, separation, and residue
field generation over the entire inverse image of one basic open. -/
def GoodOpen (f : T) (g : R) : Prop :=
  let π := algebraMap R T
  let L := Localization.Away g
  Module.Finite L (L ⊗[R] T) ∧ Algebra.Etale L (L ⊗[R] T) ∧
  Algebra.adjoin L ({(1 : L) ⊗ₜ[R] f} : Set (L ⊗[R] T)) = ⊤ ∧
  (∀ (Ω : Type) [Field Ω] (φ ψ : T →+* Ω),
    (∀ r : R, φ (π r) = ψ (π r)) → φ (π g) ≠ 0 → φ f = ψ f → φ = ψ) ∧
  (∀ (P : Ideal T) [P.IsPrime], π g ∉ P → ResidueGenerated R T f P) ∧
  Clears R T f g

section Spread
variable [Algebra R K] [Algebra R E] [Algebra T E]
  [IsScalarTower R T E] [IsScalarTower R K E]
  [IsFractionRing R K] [IsFractionRing T E] [IsDomain R] [IsDomain T]
  [Algebra.FinitePresentation R T] [FiniteDimensional K E] [Algebra.IsSeparable K E]

theorem spread (f : T) (h : K⟮algebraMap T E f⟯ = ⊤) :
    ∃ g : R, g ≠ 0 ∧ GoodOpen R T f g := by
  classical
  obtain ⟨a,ha,hét⟩ := etale_target K E R T
  obtain ⟨r,hr,hra⟩ := denominator K E R T a ha
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := R) (A := T)
  choose m hm hm' using scaled_integrality K E R T
  choose d hd hd' using clear_generator K E R T f h
  let g := r * ((∏ x ∈ s, m x) * ∏ x ∈ s, d x)
  have hg : g ≠ 0 := mul_ne_zero hr (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun x _ => hm x))
    (Finset.prod_ne_zero_iff.mpr (fun x _ => hd x)))
  have clear : Clears R T f g := by
    apply clears_of_generators _ _ _ _ _ hs
    intro x hx
    exact ⟨d x,dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem d hx) _) _,hd' x⟩
  refine ⟨g,hg,?_,?_,monogenic R T f g clear,
    fun _ _ _ _ => separates R T f g clear _ _, fun P _ => residue_generated R T f g clear P,clear⟩
  · apply finite_shrink R T g s hs
    intro x hx
    exact ⟨m x,dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem m hx) _) _,hm' x⟩
  · apply etale_shrink R T g a
    unfold g
    rw [map_mul]
    exact dvd_mul_of_dvd_left hra _
end Spread

def GoodProjection (π : R →+* T) (f : T) (g : R) : Prop :=
  let _ := π.toAlgebra
  GoodOpen R T f g

omit [Algebra R T] in
theorem projection_images (π : R →+* T) (f : T) (g : R) (h : GoodProjection R T π f g)
    {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (φ : T →+* Ω) (B : IntermediateField k Ω) (hf : φ f ∈ B)
    (base : ∀ r : R, φ (π r) ∈ B)
    (hg : φ (π g) ≠ 0) (t : T) : φ t ∈ B := by
  let _ := π.toAlgebra
  exact images_mem R T f g h.2.2.2.2.2 φ B hf base hg t

section Morphism
omit [Algebra R T]
variable [Algebra ℚ R] [Algebra ℚ T] [IsDomain R] [IsDomain T]

/-- Bind the map explicitly before forming any of the relative algebras. -/
theorem over_projection [IsNoetherianRing R] [Algebra.FiniteType ℚ T]
    (p : R →ₐ[ℚ] T) (f : T) [Algebra (FractionRing R) (FractionRing T)]
    [FiniteDimensional (FractionRing R) (FractionRing T)]
    [Algebra.IsSeparable (FractionRing R) (FractionRing T)]
    (hp : ∀ r : R, algebraMap (FractionRing R) (FractionRing T)
      (algebraMap R (FractionRing R) r) = algebraMap T (FractionRing T) (p r))
    (h : (FractionRing R)⟮algebraMap T (FractionRing T) f⟯ = ⊤) :
    ∃ g : R, g ≠ 0 ∧ GoodProjection R T p.toRingHom f g := by
  let _ : Algebra R T := p.toRingHom.toAlgebra
  let _ : IsScalarTower ℚ R T := IsScalarTower.of_algebraMap_eq fun x => (p.commutes x).symm
  let _ := Algebra.FiniteType.of_restrictScalars_finiteType ℚ R T
  let _ : Algebra.FinitePresentation R T := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let _ : IsScalarTower R (FractionRing R) (FractionRing T) :=
    IsScalarTower.of_algebraMap_eq fun r => (hp r).symm
  exact spread (FractionRing R) (FractionRing T) R T f h
end Morphism
end PolarVolumes.Specialization

namespace PolarVolumes.Incidence
open PolarVolumes.Fields PolarVolumes.Specialization MvPolynomial
variable {ι : Type} [Fintype ι] (σ : Equiv.Perm ι)

/-- The area function already belongs to the coordinate ring. -/
def regularValue : Coord σ ℚ :=
  twiceArea σ (chart (genericPt σ).val.1 (genericPt σ).val.2) *
    algebraMap ℚ (Coord σ ℚ) (1/2)

theorem map_regularValue {Ω : Type} [Field Ω] [CharZero Ω]
    (j : Coord σ ℚ →ₐ[ℚ] Ω) :
    j (regularValue σ) = twiceArea σ
      (chart (mapPair j ∘ (genericPt σ).val.1) (mapPair j (genericPt σ).val.2)) / 2 := by
  have e : chart (mapPair j ∘ (genericPt σ).val.1) (mapPair j (genericPt σ).val.2) =
    fun i => mapPair j (chart (genericPt σ).val.1 (genericPt σ).val.2 i) :=
      funext fun i => (chart_map σ j _ _ (genericPt σ).property i).symm
  rw [regularValue,e,map_mul,j.commutes]
  simp [twiceArea,det,mapPair,map_sum,div_eq_mul_inv]

theorem generic_at_point {Ω : Type} [Field Ω] [CharZero Ω] (a : ι → Ω × Ω)
    (x : Ω × Ω) (hx : critical σ a x) :
    let j := (criticalPoints σ ℚ Ω).symm ⟨(a,x),hx⟩
    mapPair j ∘ (genericPt σ).val.1 = a ∧ mapPair j (genericPt σ).val.2 = x := by
  let j := (criticalPoints σ ℚ Ω).symm ⟨(a,x),hx⟩
  have hn := natural σ j _ _ (genericPt σ).property
  have hi : (criticalPoints σ ℚ (Coord σ ℚ)).symm (genericPt σ) = AlgHom.id ℚ _ :=
    (criticalPoints σ ℚ (Coord σ ℚ)).symm_apply_apply _
  change (criticalPoints σ ℚ Ω).symm
      ⟨(mapPair j ∘ (genericPt σ).val.1,mapPair j (genericPt σ).val.2),_⟩ =
    j.comp ((criticalPoints σ ℚ (Coord σ ℚ)).symm (genericPt σ)) at hn
  rw [hi,AlgHom.comp_id] at hn
  have he := (criticalPoints σ ℚ Ω).symm.injective
    (show _ = (criticalPoints σ ℚ Ω).symm ⟨(a,x),hx⟩ from hn)
  exact ⟨congrArg (fun z => z.val.1) he,congrArg (fun z => z.val.2) he⟩

theorem value_at_point {Ω : Type} [Field Ω] [CharZero Ω] (a : ι → Ω × Ω)
    (x : Ω × Ω) (hx : critical σ a x) :
    (criticalPoints σ ℚ Ω).symm ⟨(a,x),hx⟩ (regularValue σ) = twiceArea σ (chart a x) / 2 := by
  obtain ⟨ha,hw⟩ := generic_at_point σ a x hx
  rw [map_regularValue,ha,hw]

def SeparatedOpen (g : Poly ℚ ι) : Prop :=
  GoodProjection (Poly ℚ ι) (Coord σ ℚ) (projection σ).toRingHom (regularValue σ) g

theorem exists_separated_open (n : ℕ) :
    ∃ g : Poly ℚ (Fin (n+3)), g ≠ 0 ∧ SeparatedOpen (finRotate (n+3)) g := by
  let σ := finRotate (n+3)
  let R := Poly ℚ (Fin (n+3))
  let T := Coord σ ℚ
  let _ : IsDomain T := (incidenceIrreducibility n ℚ).1
  let _ : CharZero T := charZero_of_injective_algebraMap (algebraMap ℚ T).injective
  let _ : Algebra.FiniteType R T := Algebra.FinitePresentation.of_finiteType.mpr
    (IsLocalization.Away.finitePresentation (polynomial σ ℚ))
  let _ : Algebra.FiniteType ℚ T := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  obtain ⟨alg,hproj,hfin,hsep,_,_,_,hgen,_⟩ := genericValueField n
  apply over_projection R T (projection σ) (regularValue σ) hproj
  have he := map_regularValue σ (IsScalarTower.toAlgHom ℚ T (FractionRing T))
  change algebraMap T (FractionRing T) (regularValue σ) = _ at he
  rw [he]
  exact hgen

theorem specialized_separation {Ω : Type} [Field Ω] [CharZero Ω]
    {g : Poly ℚ ι} (h : SeparatedOpen σ g) (a : ι → Ω × Ω)
    (hg : tupleEval ℚ a g ≠ 0)
    (x y : Ω × Ω) (hx : critical σ a x) (hy : critical σ a y)
    (he : twiceArea σ (chart a x) / 2 = twiceArea σ (chart a y) / 2) : x = y := by
  let j := (criticalPoints σ ℚ Ω).symm ⟨(a,x),hx⟩
  let k := (criticalPoints σ ℚ Ω).symm ⟨(a,y),hy⟩
  have ej := base_change σ a x hx
  have ek := base_change σ a y hy
  have hj (r : Poly ℚ ι) : j (projection σ r) = tupleEval ℚ a r := DFunLike.congr_fun ej r
  have hk (r : Poly ℚ ι) : k (projection σ r) = tupleEval ℚ a r := DFunLike.congr_fun ek r
  have hvalue : j (regularValue σ) = k (regularValue σ) :=
    (value_at_point σ _ _ hx).trans (he.trans (value_at_point σ _ _ hy).symm)
  have eq : j.toRingHom = k.toRingHom := h.2.2.2.1 Ω j.toRingHom k.toRingHom
    (fun r => (hj r).trans (hk r).symm) ((hj g).trans_ne hg) hvalue
  have heq := (criticalPoints σ ℚ Ω).symm.injective
    (show j = k from AlgHom.toRingHom_injective eq)
  exact congrArg (fun z => z.val.2) heq

omit [Fintype ι] in
/-- Every nonempty real open of labeled parameters intersects the chosen
basic open. No cyclicity or extremality is inferred from the open itself. -/
theorem meets_every_real_open {g : Poly ℚ ι} (hg : g ≠ 0)
    (U : Set (ι × Bool → ℝ)) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ u ∈ U, tupleEval ℚ (unpack u) g ≠ 0 := by
  by_contra! h
  apply hg
  obtain ⟨x,hx⟩ := hne
  have hn := ho.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi] at hn
  obtain ⟨I,_,t,ht,hsub⟩ := hn
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  rw [map_zero]
  apply MvPolynomial.funext_set t (fun i => infinite_of_mem_nhds _ (ht i))
  intro u hu
  rw [map_zero,eval_map]
  have eq : (aeval u : Poly ℚ ι →ₐ[ℚ] ℝ) = tupleEval ℚ (unpack u) := by
    ext ⟨i,b⟩
    cases b <;> simp [tupleEval,unpack]
  change (aeval u : Poly ℚ ι →ₐ[ℚ] ℝ) g = 0
  rw [eq]
  exact h u (hsub fun i _ => hu i (Set.mem_univ _))

theorem separated_real_point (n : ℕ) :
    ∃ g : Poly ℚ (Fin (n+3)), g ≠ 0 ∧ SeparatedOpen (finRotate (n+3)) g ∧
    ∃ u ∈ facetBox n, tupleEval ℚ (unpack u) g ≠ 0 ∧
      ∃ x, critical (finRotate (n+3)) (unpack u) x := by
  obtain ⟨g,hg,h⟩ := exists_separated_open n
  obtain ⟨u,hu,hu'⟩ := meets_every_real_open hg _ (facetBox_open n) (facetBox_nonempty n)
  exact ⟨g,hg,h,u,hu,hu',exists_critical _ _ hu.1 (facetBox_compact n hu)⟩

/-- The specialized equality of coordinate and value fields needs only
that the parameter tuple lie over the open, with no irreducibility condition. -/
theorem specialized_value_field {k Ω : Type} [Field k] [Field Ω]
    [CharZero k] [CharZero Ω] [Algebra k Ω]
    {g : Poly ℚ ι} (h : SeparatedOpen σ g) (a : ι → k × k)
    (hg : tupleEval ℚ a g ≠ 0) (x : Ω × Ω) :
    let b := fun i => (algebraMap k Ω (a i).1,algebraMap k Ω (a i).2)
    let f := twiceArea σ (chart b x) / 2
    critical σ b x → adjoin k ({x.1,x.2} : Set Ω) = k⟮f⟯ := by
  intro b f hx
  let j := (criticalPoints σ ℚ Ω).symm ⟨(b,x),hx⟩
  let B := k⟮f⟯
  have hval : j (regularValue σ) = f := value_at_point σ b x hx
  have he : j.comp (projection σ) =
      (IsScalarTower.toAlgHom ℚ k Ω).comp (tupleEval ℚ a) := by
    rw [show j.comp (projection σ) = tupleEval ℚ b from base_change σ _ _ hx]
    ext ⟨i,u⟩
    cases u <;> simp [tupleEval,b,IsScalarTower.coe_toAlgHom']
  have hb (r : Poly ℚ ι) : j (projection σ r) = algebraMap k Ω (tupleEval ℚ a r) :=
    DFunLike.congr_fun he r
  have all (t : Coord σ ℚ) : j t ∈ B := by
    apply projection_images _ _ (projection σ).toRingHom (regularValue σ) g h j.toRingHom B
    · change j (regularValue σ) ∈ B
      rw [hval]
      exact mem_adjoin_simple_self _ _
    · intro r
      change j (projection σ r) ∈ B
      rw [hb]
      exact B.algebraMap_mem _
    · change j (projection σ g) ≠ 0
      rw [hb]
      exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap k Ω).injective
        (mem_nonZeroDivisors_iff_ne_zero.mpr hg)
  apply le_antisymm
  · rw [adjoin_le_iff]
    have hpt : mapPair j (genericPt σ).val.2 = x := (generic_at_point σ b x hx).2
    rw [← hpt]
    exact Set.insert_subset (all _) (Set.singleton_subset_iff.mpr (all _))
  · rw [adjoin_le_iff,Set.singleton_subset_iff]
    have hq : chart b x = fun i => polar (b i).1 (b i).2 x.1 x.2 := by
      funext i
      simp only [chart,scale,polar,slack,paired,Ring.inverse_eq_inv,div_eq_mul_inv,
        ← sub_add_eq_sub_sub]
      apply Prod.ext <;> exact mul_comm _ _
    unfold f
    rw [hq]
    exact valueMem σ k x.1 x.2 (fun i => (a i).1) (fun i => (a i).2)
end PolarVolumes.Incidence
end
