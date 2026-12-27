import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.KrullDimension.Polynomial
import Results.Incidence
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section
open PolarVolumes.Fields MvPolynomial
namespace PolarVolumes.Incidence

variable {ι : Type} [Fintype ι] (σ : Equiv.Perm ι)
variable {k R S : Type} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

def principal (q : ι → R × R) := mass σ q * ∏ i, regularFactor σ q i

theorem map_principal (q : ι → R × R) (g : R →+* S) :
    g (principal σ q) = principal σ (fun i => (g (q i).1,g (q i).2)) := by
  simp [principal, regularFactor, moment, mass, twiceArea, det, map_sum, map_prod, map_ofNat]

abbrev Poly (k ι : Type) [Field k] := MvPolynomial (ι × Bool) k

def variablePair (k : Type) [Field k] (i : ι) : Poly k ι × Poly k ι :=
  (X (i,false),X (i,true))

def polynomial (k : Type) [Field k] := principal σ (variablePair (ι := ι) k)

abbrev Coord (k : Type) [Field k] := Localization.Away (polynomial σ k)

def tupleEval (k : Type) [Field k] [Algebra k R] (q : ι → R × R) :
    Poly k ι →ₐ[k] R :=
  aeval (fun i => if i.2 then (q i.1).2 else (q i.1).1)

theorem eval_principal (q : ι → R × R) :
    tupleEval k q (polynomial σ k) = principal σ q := by
  rw [polynomial,← AlgHom.coe_toRingHom,map_principal]
  simp [tupleEval,variablePair]

def pairOf (f : Coord σ k →ₐ[k] R) (i : ι) : R × R :=
  (f (algebraMap (Poly k ι) (Coord σ k) (X (i,false))),
   f (algebraMap (Poly k ι) (Coord σ k) (X (i,true))))

theorem eval_pairOf (f : Coord σ k →ₐ[k] R) :
    tupleEval k (pairOf σ f) = f.comp (IsScalarTower.toAlgHom k (Poly k ι) (Coord σ k)) := by
  ext ⟨i,b⟩
  cases b <;> simp [tupleEval,pairOf,IsScalarTower.coe_toAlgHom']

theorem pairOf_open (f : Coord σ k →ₐ[k] R) : openChart σ (pairOf σ f) := by
  rw [openChart_iff]
  change IsUnit (principal σ (pairOf σ f))
  rw [← eval_principal σ (k:=k),eval_pairOf]
  exact (IsLocalization.Away.algebraMap_isUnit (S := Coord σ k) (polynomial σ k)).map f

def evLift (k : Type) [Field k] [Algebra k R] (q : ι → R × R) (h : openChart σ q) :
    Coord σ k →ₐ[k] R :=
  IsLocalization.Away.liftAlgHom (polynomial σ k) (f := tupleEval k q)
    (by rw [eval_principal]; exact (openChart_iff σ q).mp h)

theorem evLift_eq (q : ι → R × R) (h : openChart σ q) (x : Poly k ι) :
    evLift σ k q h (algebraMap _ _ x) = tupleEval k q x := by
  rw [evLift,IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
  rfl

def represent (k R : Type) [Field k] [CommRing R] [Algebra k R] :
    (Coord σ k →ₐ[k] R) ≃ {q : ι → R × R // openChart σ q} where
  toFun f := ⟨pairOf σ f,pairOf_open σ f⟩
  invFun q := evLift σ k q.val q.property
  left_inv f := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (polynomial σ k))
    apply RingHom.ext
    intro a
    change evLift σ k (pairOf σ f) (pairOf_open σ f) (algebraMap _ _ a) = f (algebraMap _ _ a)
    rw [evLift_eq,eval_pairOf]
    rfl
  right_inv q := by
    apply Subtype.ext
    funext i
    change pairOf σ (evLift σ k q.val q.property) i = q.val i
    simp [pairOf,evLift_eq,tupleEval]

def criticalPoints (k R : Type) [Field k] [CommRing R] [Algebra k R] :
    (Coord σ k →ₐ[k] R) ≃ {z : (ι → R × R) × R × R // critical σ z.1 z.2} :=
  (represent σ k R).trans (incidenceEquiv σ).symm


theorem nonempty_chart [CharZero k] (i : ι) (h1 : σ i ≠ i) (h2 : σ (σ i) ≠ i) :
    ∃ q : ι → k × k, openChart σ q := by
  classical
  let q : ι → k × k := fun j => (if j = i then 1 else 0, if j = σ i then 1 else 0)
  have hm : mass σ q = 3 := by
    have e (j : ι) : det (q j) (q (σ j)) = if j = i then 1 else 0 := by
      by_cases hi : j = i
      · subst j
        simp [q,det,h1]
      by_cases hj : j = σ i
      · subst j
        simp [q,det,h1,h2]
      simp [q,det,hi,hj]
    simp [mass,twiceArea,e]
  have hu : IsUnit (mass σ q) := by rw [hm,isUnit_iff_ne_zero]; norm_num
  let r := shift q (-center σ q)
  have h : center σ r = 0 := by unfold r; rw [shiftCenter σ q _ hu,add_neg_cancel]
  refine ⟨r,?_,?_⟩
  · unfold r mass
    rw [translateArea]
    exact hu
  · intro j
    simp [h, paired]

theorem poly_ne_zero [CharZero k] (i : ι) (h1 : σ i ≠ i) (h2 : σ (σ i) ≠ i) :
    polynomial σ k ≠ 0 := by
  obtain ⟨q,h⟩ := nonempty_chart σ (k:=k) i h1 h2
  have h' : IsUnit (principal σ q) := (openChart_iff σ q).mp h
  rw [← eval_principal σ (k:=k)] at h'
  intro e
  exact h'.ne_zero (by rw [e,map_zero])

theorem domain [CharZero k] (i : ι) (h1 : σ i ≠ i) (h2 : σ (σ i) ≠ i) :
    IsDomain (Coord σ k) :=
  Localization.Away.isDomain (poly_ne_zero σ i h1 h2)

def mapPair (g : R →ₐ[k] S) (x : R × R) := (g x.1,g x.2)

theorem chart_map (g : R →ₐ[k] S) (a : ι → R × R) (x : R × R)
    (h : critical σ a x) (i : ι) :
    mapPair g (chart a x i) = chart (mapPair g ∘ a) (mapPair g x) i := by
  unfold mapPair chart scale
  simp only [Function.comp_apply,map_mul,(h.1 i).map_ringInverse g]
  simp [paired]

theorem map_critical (g : R →ₐ[k] S) (a : ι → R × R) (x : R × R)
    (h : critical σ a x) : critical σ (mapPair g ∘ a) (mapPair g x) := by
  have em : chart (mapPair g ∘ a) (mapPair g x) = fun i => mapPair g (chart a x i) :=
    funext fun i => (chart_map σ g a x h i).symm
  refine ⟨fun i => ?_,?_,?_,?_⟩
  · simpa [paired,mapPair] using (h.1 i).map g
  · have hu := h.2.1.map g
    rw [em]
    simpa [mass,twiceArea,det,mapPair,map_sum,map_ofNat] using hu
  · rw [em]
    simpa [moment,det,mapPair,map_sum] using congrArg g h.2.2.1
  · rw [em]
    simpa [moment,det,mapPair,map_sum] using congrArg g h.2.2.2

theorem natural (g : R →ₐ[k] S) (a : ι → R × R) (x : R × R)
    (h : critical σ a x) :
    (criticalPoints σ k S).symm ⟨(mapPair g ∘ a,mapPair g x), map_critical σ g a x h⟩ =
       g.comp ((criticalPoints σ k R).symm ⟨(a,x),h⟩) := by
  apply (represent σ k S).injective
  unfold criticalPoints
  rw [Equiv.symm_trans_apply,Equiv.apply_symm_apply]
  apply Subtype.ext
  change shift (chart (mapPair g ∘ a) (mapPair g x)) (mapPair g x) =
    pairOf σ (g.comp ((represent σ k R).symm ((incidenceEquiv σ) ⟨(a,x),h⟩)))
  let r := (incidenceEquiv (R:=R) σ) ⟨(a,x),h⟩
  have e : pairOf σ ((represent σ k R).symm r) = r.val :=
    congrArg Subtype.val ((represent σ k R).apply_symm_apply r)
  funext i
  change _ = mapPair g (pairOf σ ((represent σ k R).symm r) i)
  rw [e]
  change shift _ _ i = mapPair g (shift (chart a x) x i)
  simp only [shift,← chart_map σ g a x h]
  simp [mapPair]


theorem cycle_pair (n : ℕ) :
    ∃ i : Fin (n+3), finRotate _ i ≠ i ∧ finRotate _ (finRotate _ i) ≠ i := by
  refine ⟨⟨0,by omega⟩, ?_⟩
  rw [finRotate_of_lt (show 0 < n+2 by omega), finRotate_of_lt (show 1 < n+2 by omega)]
  constructor <;> intro h <;> have := congrArg Fin.val h <;> simp at this

/-- The coordinate algebra represents the full unit and moment conditions.
The universal property is natural by 'natural'. The same construction
applies over every characteristic-zero extension of the constants. -/
theorem incidenceIrreducibility (n : ℕ) (k : Type) [Field k] [CharZero k] :
    IsDomain (Coord (finRotate (n+3)) k) ∧
    IrreducibleSpace (PrimeSpectrum (Coord (finRotate (n+3)) k)) := by
  obtain ⟨i,h1,h2⟩ := cycle_pair n
  have := domain (finRotate (n+3)) (k:=k) i h1 h2
  exact ⟨inferInstance,inferInstance⟩

section Dim
variable {J : Type} [Fintype J]

def freeze (v : J → k) (n : ℕ) : MvPolynomial J k →ₐ[k] MvPolynomial J k :=
  aeval fun j => if (Fintype.equivFin J j).val < n then C (v j) else X j

lemma freeze_mono (v : J → k) {a b : ℕ} (hab : a ≤ b) :
    (freeze v b).comp (freeze v a) = freeze v b := by
  ext j
  by_cases h : (Fintype.equivFin J j).val < a
  · simp [freeze,h,h.trans_le hab]
  · simp [freeze,h]

lemma freeze_eval (v : J → k) (a : ℕ) : (aeval v).comp (freeze v a) = aeval v := by
  ext j
  by_cases h : (Fintype.equivFin J j).val < a <;> simp [freeze,h]

lemma freeze_strict (v : J → k) {a b : ℕ} (hab : a < b) (ha : a < Fintype.card J) :
    RingHom.ker (freeze v a).toRingHom < RingHom.ker (freeze v b).toRingHom := by
  constructor
  · intro p hp
    change freeze v b p = 0
    change freeze v a p = 0 at hp
    have H := DFunLike.congr_fun (freeze_mono v hab.le) p
    rw [AlgHom.comp_apply,hp,map_zero] at H
    exact H.symm
  · intro h
    let j := (Fintype.equivFin J).symm ⟨a,ha⟩
    have hj : (Fintype.equivFin J j).val = a := by simp [j]
    have h1 : X j - C (v j) ∈ RingHom.ker (freeze v b).toRingHom := by
      change freeze v b _ = 0
      simp [freeze,hj,hab]
    have h2 := h h1
    change freeze v a (X j - C (v j)) = 0 at h2
    simp [freeze,hj] at h2
    have e := congrArg (aeval (fun _ : J => v j + 1)) h2
    simp at e

lemma away_dimension (P : MvPolynomial J k) (v : J → k) (hv : aeval v P ≠ 0) :
    ringKrullDim (Localization.Away P) = Fintype.card J := by
  let M := Submonoid.powers P
  let e := IsLocalization.primeSpectrumOrderIso M (Localization.Away P)
  have upper : ringKrullDim (Localization.Away P) ≤ ringKrullDim (MvPolynomial J k) :=
    Order.krullDim_le_of_strictMono (fun x => (e x).val) (fun _ _ h => e.strictMono h)
  have hu : ringKrullDim (MvPolynomial J k) = Fintype.card J := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,Nat.card_eq_fintype_card,
      ringKrullDim_eq_zero_of_field,zero_add]
  refine le_antisymm (upper.trans_eq hu) ?_
  have dis (a : ℕ) : Disjoint (M : Set (MvPolynomial J k))
      (RingHom.ker (freeze v a).toRingHom : Set (MvPolynomial J k)) := by
    rw [Set.disjoint_left]
    rintro g ⟨m,rfl⟩ hg
    change freeze v a (P^m) = 0 at hg
    have he := DFunLike.congr_fun (freeze_eval v a) (P^m)
    rw [AlgHom.comp_apply,hg,map_zero,map_pow] at he
    exact pow_ne_zero _ hv he.symm
  let chart : Fin (Fintype.card J + 1) → PrimeSpectrum (Localization.Away P) :=
    fun a => e.symm ⟨⟨RingHom.ker (freeze v a.val).toRingHom, RingHom.ker_isPrime _⟩, dis a.val⟩
  have mono : StrictMono chart := by
    intro a b hab
    apply e.symm.strictMono
    exact freeze_strict v (show a.val < b.val from hab)
      (lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt))
  exact Order.LTSeries.length_le_krullDim (LTSeries.mk _ chart mono)

end Dim

theorem incidenceDimension (n : ℕ) (k : Type) [Field k] [CharZero k] :
    ringKrullDim (Coord (finRotate (n+3)) k) = ↑(2*(n+3)) := by
  obtain ⟨i,h1,h2⟩ := cycle_pair n
  obtain ⟨q,hq⟩ := nonempty_chart (finRotate (n+3)) (k:=k) i h1 h2
  have h : tupleEval k q (polynomial (finRotate (n+3)) k) ≠ 0 := by
    rw [eval_principal]
    exact ((openChart_iff _ _).mp hq).ne_zero
  unfold tupleEval at h
  unfold Coord
  rw [away_dimension _ _ h]
  simp [Nat.mul_comm]

end PolarVolumes.Incidence
