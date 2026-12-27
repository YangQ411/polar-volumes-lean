import Results.Fields

/-! Centering on arbitrary commutative rings. The unnormalized moments are
six times the signed first moments and the scalar denominator is six
times the signed area. Over any ℚ-algebra these factors are units.
This file proves coordinate identities on ring-valued points. -/

noncomputable section
namespace PolarVolumes.Incidence
open PolarVolumes.Fields

variable {ι R : Type*} [Fintype ι] [CommRing R] (σ : Equiv.Perm ι)

def shift (q : ι → R × R) (w : R × R) := fun i => q i + w

theorem translateArea (q : ι → R × R) (w : R × R) :
    twiceArea σ (shift q w) = twiceArea σ q := by
  have h (i : ι) : det (shift q w i) (shift q w (σ i)) =
      det (q i) (q (σ i)) + (det w (q (σ i)) - det w (q i)) := by
    simp only [det, shift, Prod.fst_add, Prod.snd_add]
    ring
  unfold twiceArea
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp σ (fun i => det w (q i)),sub_self,add_zero]

def mass (q : ι → R × R) := 3 * twiceArea σ q

theorem translateMoment (q : ι → R × R) (w : R × R)
    (j : R × R → R) (hj : j = Prod.fst ∨ j = Prod.snd) :
    moment σ (shift q w) j = moment σ q j + mass σ q * j w := by
  let g := fun i => det w (q i) * (j (q i) + 2*j w)
  have h (i : ι) : det (shift q w i) (shift q w (σ i)) *
      (j (shift q w i) + j (shift q w (σ i))) =
      det (q i) (q (σ i)) * (j (q i) + j (q (σ i))) +
      3 * j w * det (q i) (q (σ i)) + (g (σ i) - g i) := by
    unfold g
    rcases hj with rfl | rfl <;> simp only [det, shift, Prod.fst_add, Prod.snd_add] <;> ring
  unfold moment mass twiceArea
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp σ g, sub_self, add_zero, ← Finset.mul_sum]
  ring

def center (q : ι → R × R) : R × R :=
  (Ring.inverse (mass σ q) * moment σ q Prod.fst,
   Ring.inverse (mass σ q) * moment σ q Prod.snd)

theorem shiftCenter (q : ι → R × R) (w : R × R) (hm : IsUnit (mass σ q)) :
    center σ (shift q w) = center σ q + w := by
  have h : mass σ (shift q w) = mass σ q := by unfold mass; rw [translateArea]
  unfold center
  rw [h,translateMoment σ q w Prod.fst (Or.inl rfl),
    translateMoment σ q w Prod.snd (Or.inr rfl)]
  simp only [mul_add, Ring.inverse_mul_cancel_left _ _ hm]
  rfl

def paired (q x : R × R) := q.1*x.1 + q.2*x.2
def valid (q : ι → R × R) (x : R × R) : Prop :=
  IsUnit (mass σ q) ∧ moment σ q Prod.fst = 0 ∧ moment σ q Prod.snd = 0 ∧
    ∀ i, IsUnit (1 + paired (q i) x)

def openChart (r : ι → R × R) : Prop :=
  IsUnit (mass σ r) ∧
    ∀ i, IsUnit (1 + paired (r i - center σ r) (center σ r))

theorem forward (q : ι → R × R) (x : R × R) (h : valid σ q x) :
    openChart σ (shift q x) ∧ center σ (shift q x) = x := by
  obtain ⟨hm,ha,hb,hu⟩ := h
  have hc : center σ q = 0 := by simp [center,ha,hb,Prod.mk_zero_zero]
  have he : center σ (shift q x) = x := by rw [shiftCenter σ q x hm,hc,zero_add]
  refine ⟨⟨?_,?_⟩,he⟩
  · unfold mass; rw [translateArea]; exact hm
  · intro i
    rw [he]
    simpa only [shift, add_sub_cancel_right] using hu i

theorem backward (r : ι → R × R) (h : openChart σ r) :
    valid σ (shift r (-center σ r)) (center σ r) := by
  obtain ⟨hm,hu⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · unfold mass; rw [translateArea]; exact hm
  · rw [translateMoment σ r _ Prod.fst (Or.inl rfl)]
    simp only [center, Prod.fst_neg, mul_neg, Ring.mul_inverse_cancel_left _ _ hm, add_neg_cancel]
  · rw [translateMoment σ r _ Prod.snd (Or.inr rfl)]
    simp only [center, Prod.snd_neg, mul_neg, Ring.mul_inverse_cancel_left _ _ hm, add_neg_cancel]
  · intro i
    simpa only [shift, sub_eq_add_neg] using hu i

def centeredEquiv :
    {z : (ι → R × R) × R × R // valid σ z.1 z.2} ≃
    {r : ι → R × R // openChart σ r} where
  toFun z := ⟨shift z.val.1 z.val.2,(forward σ _ _ z.property).1⟩
  invFun r := ⟨(shift r.val (-center σ r.val),center σ r.val),backward σ _ r.property⟩
  left_inv := by
    rintro ⟨⟨q,x⟩,h⟩
    apply Subtype.ext
    change (shift (shift q x) (-center σ (shift q x)),center σ (shift q x)) = (q,x)
    rw [(forward σ q x h).2]
    congr 1
    funext i
    simp [shift]
  right_inv := by
    intro r
    apply Subtype.ext
    funext i
    change (r.val i + -center σ r.val) + center σ r.val = _
    simp

def scale (a x : R × R) : R × R :=
  (Ring.inverse (1 - paired a x) * a.1, Ring.inverse (1 - paired a x) * a.2)

theorem denominator (a x : R × R) (h : IsUnit (1 - paired a x)) :
    1 - paired (scale a x) (-x) = Ring.inverse (1 - paired a x) := by
  have h0 := Ring.inverse_mul_cancel _ h
  simp only [scale,paired,Prod.fst_neg,Prod.snd_neg] at h0 ⊢
  linear_combination -h0

theorem inverseScale (a x : R × R) (h : IsUnit (1 - paired a x)) :
    scale (scale a x) (-x) = a := by
  unfold scale
  rw [show 1 - paired (Ring.inverse (1 - paired a x) * a.1,
      Ring.inverse (1 - paired a x) * a.2) (-x) = _ from denominator a x h,
    Ring.inverse_inverse h]
  simp only [Ring.mul_inverse_cancel_left _ _ h]

def chart (a : ι → R × R) (x : R × R) := fun i => scale (a i) x

def critical (a : ι → R × R) (x : R × R) : Prop :=
  (∀ i, IsUnit (1 - paired (a i) x)) ∧ IsUnit (mass σ (chart a x)) ∧
    moment σ (chart a x) Prod.fst = 0 ∧ moment σ (chart a x) Prod.snd = 0

theorem forwardChart (a : ι → R × R) (x : R × R) (h : critical σ a x) :
    valid σ (chart a x) x := by
  refine ⟨h.2.1,h.2.2.1,h.2.2.2,?_⟩
  intro i
  have he : 1 + paired (chart a x i) x = 1 - paired (scale (a i) x) (-x) := by
    simp only [chart,paired,Prod.fst_neg,Prod.snd_neg]
    ring
  rw [he,denominator _ _ (h.1 i)]
  exact (h.1 i).ringInverse

theorem backwardsChart (q : ι → R × R) (x : R × R) (h : valid σ q x) :
    critical σ (chart q (-x)) x ∧ chart (chart q (-x)) x = q := by
  have hu (i : ι) : IsUnit (1 - paired (q i) (-x)) := by
    rw [show 1 - paired (q i) (-x) = 1 + paired (q i) x by
      simp only [paired,Prod.fst_neg,Prod.snd_neg]; ring]
    exact h.2.2.2 i
  have he : chart (chart q (-x)) x = q := by
    funext i
    simpa only [chart,neg_neg] using inverseScale (q i) (-x) (hu i)
  refine ⟨?_,he⟩
  unfold critical
  rw [he]
  refine ⟨?_,h.1,h.2.1,h.2.2.1⟩
  intro i
  have h0 := denominator (q i) (-x) (hu i)
  rw [neg_neg] at h0
  unfold chart
  rw [h0]
  exact (hu i).ringInverse

def incidenceEquiv :
    {z : (ι → R × R) × R × R // critical σ z.1 z.2} ≃
    {r : ι → R × R // openChart σ r} :=
  Equiv.trans
    { toFun := fun z => ⟨(chart z.val.1 z.val.2,z.val.2),forwardChart σ _ _ z.property⟩
      invFun := fun z => ⟨(chart z.val.1 (-z.val.2),z.val.2),(backwardsChart σ _ _ z.property).1⟩
      left_inv := by
        rintro ⟨⟨a,x⟩,h⟩
        apply Subtype.ext
        change (chart (chart a x) (-x),x) = (a,x)
        congr 1
        funext i
        exact inverseScale _ _ (h.1 i)
      right_inv := by
        rintro ⟨⟨q,x⟩,h⟩
        apply Subtype.ext
        change (chart (chart q (-x)) x,x) = (q,x)
        rw [(backwardsChart σ q x h).2] }
    (centeredEquiv σ)

def regularFactor (r : ι → R × R) (i : ι) :=
  let m := mass σ r
  let b := moment σ r Prod.fst
  let c := moment σ r Prod.snd
  m^2 + (m * (r i).1 - b)*b + (m * (r i).2 - c)*c

theorem clearing (r : ι → R × R) (h : IsUnit (mass σ r)) (i : ι) :
    regularFactor σ r i = (mass σ r)^2 * (1 + paired (r i - center σ r) (center σ r)) := by
  have h₁ := Ring.mul_inverse_cancel_left _ (moment σ r Prod.fst) h
  have h₂ := Ring.mul_inverse_cancel_left _ (moment σ r Prod.snd) h
  unfold regularFactor
  dsimp only [center,paired,Prod.fst_sub,Prod.snd_sub]
  generalize Ring.inverse (mass σ r) = b at h₁ h₂ ⊢
  linear_combination
    ((mass σ r*b+1)*moment σ r Prod.fst - mass σ r*(r i).1)*h₁ +
    ((mass σ r*b+1)*moment σ r Prod.snd - mass σ r*(r i).2)*h₂

theorem openChart_iff (r : ι → R × R) :
    openChart σ r ↔ IsUnit (mass σ r * ∏ i, regularFactor σ r i) := by
  rw [IsUnit.mul_iff, IsUnit.prod_univ_iff]
  apply and_congr_right
  intro hm
  apply forall_congr'
  intro i
  rw [clearing σ r hm,IsUnit.mul_iff]
  exact (and_iff_right (hm.pow 2)).symm

open TrivSqZeroExt

def jet (a b : R) : DualNumber R := inl a + inr b

def liftPair (x v : R × R) := (jet x.1 v.1, jet x.2 v.2)

lemma jet_mul (a b c d : R) : jet a b * jet c d = jet (a*c) (a*d+b*c) := by
  apply TrivSqZeroExt.ext
  · simp [jet]
  · rw [DualNumber.snd_mul]; simp [jet]

lemma jetFraction (d n h : R) (hd : IsUnit d) :
    Ring.inverse (jet d (-h)) * jet n 0 =
      jet (Ring.inverse d*n) ((Ring.inverse d*h) * (Ring.inverse d*n)) := by
  have hu : IsUnit (jet d (-h)) := by rw [isUnit_iff_isUnit_fst]; simpa [jet]
  rw [Ring.inverse_mul_eq_iff_eq_mul _ _ _ hu,jet_mul, Ring.mul_inverse_cancel_left _ _ hd,
    ← mul_assoc d, Ring.mul_inverse_cancel_left _ _ hd]
  congr 1
  ring

theorem chartVelocity (a x v : R × R) (h : IsUnit (1 - paired a x)) :
    let q := scale a x
    scale (liftPair a 0) (liftPair x v) =
      liftPair q (paired q v * q.1,paired q v * q.2) := by
  have hd : 1 - paired (liftPair a 0) (liftPair x v) =
      jet (1 - paired a x) (-paired a v) := by
    apply TrivSqZeroExt.ext
    · simp [paired,liftPair,jet]
    · simp only [paired,liftPair,jet_mul]
      simp [jet]
  have hp : paired (scale a x) v = Ring.inverse (1-paired a x) * paired a v := by
    simp only [scale,paired]
    ring
  intro q
  unfold q
  rw [hp]
  unfold scale
  rw [hd]
  simp only [liftPair, Prod.fst_zero, Prod.snd_zero,jetFraction _ _ _ h]

def differential (a : ι → R × R) (x v : R × R) :=
  (twiceArea σ (chart (fun i => liftPair (a i) 0) (liftPair x v))).snd

theorem derivativeFormula (a : ι → R × R) (x v : R × R) (h : ∀ i, IsUnit (1 - paired (a i) x)) :
    differential σ a x v = moment σ (chart a x) Prod.fst * v.1 +
      moment σ (chart a x) Prod.snd * v.2 := by
  unfold differential twiceArea moment
  rw [TrivSqZeroExt.snd_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold chart
  rw [chartVelocity (a i) x v (h i), chartVelocity (a (σ i)) x v (h (σ i))]
  simp only [liftPair,det,TrivSqZeroExt.snd_sub,DualNumber.snd_mul]
  simp [jet,paired]
  ring

theorem stationaryIff (a : ι → R × R) (x : R × R) (h : ∀ i, IsUnit (1 - paired (a i) x)) :
    (differential σ a x (1,0) = 0 ∧ differential σ a x (0,1) = 0) ↔
    (moment σ (chart a x) Prod.fst = 0 ∧ moment σ (chart a x) Prod.snd = 0) := by
  simp [derivativeFormula σ a x _ h]

open IntermediateField

theorem fieldFromStationarity (K E : Type*) [Field K] [CharZero K] [Field E]
    [Algebra K E] [FiniteDimensional K E] [Algebra (MvPolynomial (ι × Bool) ℚ) K]
    [IsFractionRing (MvPolynomial (ι × Bool) ℚ) K] (x : E × E) :
    let a := fun i : ι => (algebraMap K E (param K false i),algebraMap K E (param K true i))
    let f := twiceArea σ (chart a x) / 2
    (∀ i, 1 - paired (a i) x ≠ 0) →
    differential σ a x (1,0) = 0 → differential σ a x (0,1) = 0 → f ≠ 0 →
    adjoin K ({x.1,x.2} : Set E) = K⟮f⟯ := by
  intro a f hs hx hy hf
  have h := (stationaryIff σ a x (fun i => isUnit_iff_ne_zero.mpr (hs i))).mp ⟨hx,hy⟩
  have he : chart a x = fun i => polar (a i).1 (a i).2 x.1 x.2 := by
    funext i
    simp only [chart,scale,polar,slack,paired,Ring.inverse_eq_inv,div_eq_mul_inv,
      ← sub_add_eq_sub_sub]
    apply Prod.ext <;> exact mul_comm _ _
  unfold f at hf ⊢
  rw [he] at hf h ⊢
  apply criticalValueField σ K x.1 x.2 _ h.1 h.2 hf
  intro i
  change slack (a i).1 (a i).2 x.1 x.2 ≠ 0
  simpa only [slack,paired,sub_add_eq_sub_sub] using hs i

theorem embeddingsSeparate {K E Ω : Type*} [Field K] [Field E] [Field Ω]
    [Algebra K E] [Algebra K Ω] {x y f : E}
    (he : adjoin K ({x,y} : Set E) = K⟮f⟯)
    (φ ψ : adjoin K ({x,y} : Set E) →ₐ[K] Ω)
    (h : φ ⟨f,he.ge (mem_adjoin_simple_self K f)⟩ =
         ψ ⟨f,he.ge (mem_adjoin_simple_self K f)⟩) : φ = ψ := by
  apply algHom_ext_of_eq_adjoin K he
  intro w hw
  rw [Set.mem_singleton_iff] at hw
  subst w
  exact h

end PolarVolumes.Incidence
