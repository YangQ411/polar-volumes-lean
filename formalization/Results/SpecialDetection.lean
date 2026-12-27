import Results.Model
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Ideal

noncomputable section
namespace PolarVolumes.Special
open Polynomial TrivSqZeroExt
open scoped nonZeroDivisors DualNumber

/-- Over a characteristic-zero field, choose a transcendence basis and
use separability over the resulting rational function field. -/
theorem smooth_real (K : Type) [Field K] [CharZero K] [Algebra K ℝ] :
    Algebra.FormallySmooth K ℝ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℝ
  let _ := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

/-- A first-order perturbation on a subfield extends to the reals. -/
theorem extend_dual (K : Type) [Field K] [CharZero K] [Algebra K ℝ]
    (g : K →+* DualNumber ℝ) (hg : ∀ x, (g x).fst = algebraMap K ℝ x) :
    ∃ F : ℝ →+* DualNumber ℝ, (∀ x, (F x).fst = x) ∧
      ∀ a : K, F (algebraMap K ℝ a) = g a := by
  let _ : Algebra K (DualNumber ℝ) := g.toAlgebra
  let π : DualNumber ℝ →ₐ[K] ℝ := {
    toRingHom := (fstHom ℝ ℝ ℝ).toRingHom
    commutes' := hg }
  have hs : Function.Surjective π := fun x => ⟨inl x,rfl⟩
  have hn : IsNilpotent (RingHom.ker π.toRingHom) := ⟨2,kerIdeal_sq ℝ ℝ⟩
  let _ := smooth_real K
  let F := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K ℝ) π hs hn
  exact ⟨F.toRingHom,fun x => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K ℝ) π hs hn x,
    fun a => F.commutes a⟩

/-- The usual infinitesimal perturbation of a transcendental real. -/
theorem dual_transcendental (x : ℝ) (h : Transcendental ℚ x) :
    ∃ F : ℝ →+* DualNumber ℝ, (∀ z, (F z).fst = z) ∧ F x = inl x + ε := by
  let R := ℚ[X]
  let K := FractionRing R
  let e : R →+* ℝ := (aeval x : ℚ[X] →ₐ[ℚ] ℝ).toRingHom
  have hi : Function.Injective e := transcendental_iff_injective.mp h
  let _ : Algebra K ℝ := (IsFractionRing.lift hi : K →+* ℝ).toAlgebra
  let g : R →+* DualNumber ℝ := (aeval (inl x + ε) : ℚ[X] →ₐ[ℚ] DualNumber ℝ).toRingHom
  let π := (fstHom ℝ ℝ ℝ).toRingHom
  have hg : π.comp g = e := by
    apply Polynomial.ringHom_ext
    · intro q
      change (aeval (inl x + ε : DualNumber ℝ) (C q)).fst = aeval x (C q)
      rw [aeval_C,aeval_C]
      exact (fstHom ℚ ℝ ℝ).commutes q
    · change (aeval (inl x + ε : DualNumber ℝ) (X : ℚ[X])).fst = aeval x (X : ℚ[X])
      simp
  have hu (s : R⁰) : IsUnit (g s) := by
    rw [isUnit_iff_isUnit_fst,isUnit_iff_ne_zero]
    change (π.comp g) s ≠ 0
    rw [hg]
    exact (map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero s.property)
  let G : K →+* DualNumber ℝ := IsLocalization.lift hu
  have he (p : R) : algebraMap K ℝ (algebraMap R K p) = e p :=
    IsFractionRing.lift_algebraMap hi p
  have he' : π.comp G = algebraMap K ℝ := by
    apply IsLocalization.ringHom_ext R⁰
    apply RingHom.ext
    intro p
    change π (IsLocalization.lift (S := K) hu (algebraMap R K p)) = _
    rw [IsLocalization.lift_eq,RingHom.comp_apply,he]
    exact DFunLike.congr_fun hg p
  obtain ⟨F,hF,hmap⟩ := extend_dual K G (DFunLike.congr_fun he')
  refine ⟨F,hF,?_⟩
  have hx : algebraMap K ℝ (algebraMap R K X) = x := (he X).trans (aeval_X _)
  rw [← hx,hmap]
  unfold G
  rw [IsLocalization.lift_eq,hx]
  exact aeval_X _

/-- A transcendental coordinate is detected by a field derivation. -/
theorem detect (x : ℝ) (h : Transcendental ℚ x) :
    ∃ D : Derivation ℤ ℝ ℝ, D x = 1 := by
  obtain ⟨F,hF,hx⟩ := dual_transcendental x h
  let d : ℝ →ₗ[ℤ] ℝ :=
    (sndHom ℝ ℝ).toAddMonoidHom.toIntLinearMap.comp F.toAddMonoidHom.toIntLinearMap
  have hl (a b : ℝ) : d (a*b) = a * d b + b * d a := by
    change (F (a*b)).snd = a * (F b).snd + b * (F a).snd
    rw [map_mul,DualNumber.snd_mul,hF,hF,mul_comm (F a).snd]
  refine ⟨Derivation.mk' d hl,?_⟩
  change (F x).snd = 1
  simp [hx]

theorem rational_zero (D : Derivation ℤ ℝ ℝ) (q : ℚ) : D (q : ℝ) = 0 := by
  rw [Rat.cast_def,Derivation.leibniz_div]
  simp

/-- A real killed by every field derivation is algebraic over ℚ. -/
theorem algebraic_of_fixed (x : ℝ) (h : ∀ D : Derivation ℤ ℝ ℝ, D x = 0) :
    IsAlgebraic ℚ x := by
  by_contra hn
  obtain ⟨D,hD⟩ := detect x hn
  exact zero_ne_one ((h D).symm.trans hD)

theorem correction_jet (D : Derivation ℤ ℝ ℝ) (w a b : ℝ)
    (hw : D w = 0) (ha : 0 < a) (hb : 0 < b) :
    D (PentagonExact.correction w a b (D a) (D b)) =
      PentagonExact.correction w a b (D (D a)) (D (D b)) -
        w*((b*D a)^2 + (a*D b)^2 + (b*D a + a*D b)^2)/(a*b)^3 := by
  unfold PentagonExact.correction
  rw [Derivation.leibniz_div,pow_two]
  simp only [pow_two, Derivation.leibniz, map_add, smul_eq_mul,hw]
  field_simp
  ring

open PolarVolumes.Area
variable {ι : Type} [Fintype ι] [Nonempty ι] (F : Fan ι)

/-- Rational vertices, in the original coordinates of the polygon. -/
def rationalVertices : Prop :=
  ∀ i k, ∃ r : ℚ, F.p i k = (r : ℝ)

section
variable (D : Derivation ℤ ℝ ℝ)
def velocity (x : Plane) : Plane := fun j => D (x j)

omit [Fintype ι] [Nonempty ι] in
lemma fixedNormals (hp : ∀ i k, D (F.p i k) = 0) (i : ι) (k : Fin 2) :
    D (F.u i k) = 0 := by
  have h₀ : F.u i 0 = F.p (F.next i) 1 - F.p i 1 := by
    have h := F.rot i ![0,1]
    simp [wedge,dot] at h
    linarith
  have h₁ : F.u i 1 = F.p i 0 - F.p (F.next i) 0 := by
    simpa [wedge,dot] using F.rot i ![1,0]
  fin_cases k <;> simp [h₀,h₁,hp]

omit [Fintype ι] [Nonempty ι] in
lemma fixedNum (hu : ∀ i k, D (F.u i k) = 0) (i : ι) : D (F.num i) = 0 := by
  simp [Fan.num,wedge,Derivation.leibniz_div,Derivation.leibniz,hu,
    show (2:ℝ) = 1+1 by norm_num]

omit [Fintype ι] [Nonempty ι] in
lemma varyingDot (hu : ∀ i k, D (F.u i k) = 0) (i : ι) (x : Plane) :
    D (dot x (F.u i)) = dot (velocity D x) (F.u i) := by
  simp [dot,velocity,Derivation.leibniz,hu,mul_comm]

omit [Fintype ι] [Nonempty ι] in
lemma varyingSlack (hp : ∀ i k, D (F.p i k) = 0) (i : ι) (x : Plane) :
    D (F.slack i x) = F.slope i (velocity D x) := by
  unfold Fan.slack Fan.slope
  rw [map_sub,varyingDot F D (fixedNormals F D hp),varyingDot F D (fixedNormals F D hp)]
  simp [velocity,dot,hp]

omit [Fintype ι] [Nonempty ι] in
lemma varyingSlope (hu : ∀ i k, D (F.u i k) = 0) (i : ι) (v : Plane) :
    D (F.slope i v) = F.slope i (velocity D v) := by
  unfold Fan.slope
  rw [map_neg,varyingDot F D hu]

lemma varyingCorrection (hp : ∀ i k, D (F.p i k) = 0) (x : Plane)
    (hx : x ∈ interior F.body) (i : ι) :
    D (F.correction x (velocity D x) i) =
      F.correction x (velocity D (velocity D x)) i - F.curvature x (velocity D x) i := by
  have hs := (F.interior_iff _).mp hx
  have hu := fixedNormals F D hp
  have he := correction_jet D _ _ _ (fixedNum F D hu i) (hs (F.prev i)) (hs i)
  simp only [varyingSlack F D hp,varyingSlope F D hu] at he
  exact he

/-- No variation along a derivation fixing the vertices is compatible
with stationarity. Testing in the velocity direction yields exactly the
positive directional Hessian, after the acceleration term cancels. -/
theorem fixedMinimizer (hp : ∀ i k, D (F.p i k) = 0) (x : Plane)
    (hx : x ∈ interior F.body) (hm : IsMinOn F.polarArea (interior F.body) x) :
    velocity D x = 0 := by
  have h := congrArg D (F.stationary x hx hm (velocity D x))
  rw [map_sum,map_zero] at h
  simp only [varyingCorrection F D hp x hx,Finset.sum_sub_distrib,F.stationary x hx hm,
    zero_sub,neg_eq_zero] at h
  by_contra hn
  exact (F.hessian_positive x _ hx hn).1.ne' h

theorem fixedValue (hp : ∀ i k, D (F.p i k) = 0) (x : Plane)
    (hx : x ∈ interior F.body) (hm : IsMinOn F.polarArea (interior F.body) x) :
    D (F.polarArea x) = 0 := by
  rw [← F.model_eq x hx,Fan.model,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hu := fixedNormals F D hp
  simp [Fan.term,Derivation.leibniz_div,Derivation.leibniz,
    fixedNum F D hu,varyingSlack F D hp,fixedMinimizer F D hp x hx hm,Fan.slope,dot]
end

theorem algebraic_minimum_of_fixed
    (h : ∀ D : Derivation ℤ ℝ ℝ, ∀ i k, D (F.p i k) = 0)
    (x : Plane) (hx : x ∈ interior F.body) (hm : IsMinOn F.polarArea (interior F.body) x) :
    (∀ k, IsAlgebraic ℚ (x k)) ∧ IsAlgebraic ℚ (F.polarArea x) := by
  constructor
  · intro k
    apply algebraic_of_fixed
    intro D
    exact congrFun (fixedMinimizer F D (h D) x hx hm) k
  · exact algebraic_of_fixed _ (fun D => fixedValue F D (h D) x hx hm)

/-- The actual polar minimum and both coordinates are algebraic at every
rational polygon, even if a different part of its critical fiber is singular. -/
theorem algebraic_minimum (hr : rationalVertices F)
    (x : Plane) (hx : x ∈ interior F.body) (hm : IsMinOn F.polarArea (interior F.body) x) :
    (∀ k, IsAlgebraic ℚ (x k)) ∧ IsAlgebraic ℚ (F.polarArea x) := by
  apply algebraic_minimum_of_fixed F _ x hx hm
  intro D i k
  obtain ⟨r,he⟩ := hr i k
  exact he.symm ▸ rational_zero D r

theorem rational_polygon (hr : rationalVertices F) (ho : (interior F.body).Nonempty) :
    ∃! x : Plane, x ∈ interior F.body ∧ IsMinOn F.polarArea (interior F.body) x ∧
      (∀ k, IsAlgebraic ℚ (x k)) ∧ IsAlgebraic ℚ (F.polarArea x) := by
  obtain ⟨x,⟨hx,hm⟩,hu⟩ := F.uniqueMinimum ho
  exact ⟨x,⟨hx,hm,algebraic_minimum F hr x hx hm⟩,fun z hz => hu z ⟨hz.1,hz.2.1⟩⟩

/-- The normalized rational-facet formulation gives the very same conclusion.
An incident pair of line equations kills the infinitesimal vertex motion. -/
theorem algebraic_minimum_of_facets (ho : (0 : Plane) ∈ interior F.body)
    (hr : ∀ i k, ∃ q : ℚ, F.normal i 0 k = (q : ℝ))
    (x : Plane) (hx : x ∈ interior F.body) (hm : IsMinOn F.polarArea (interior F.body) x) :
    (∀ k, IsAlgebraic ℚ (x k)) ∧ IsAlgebraic ℚ (F.polarArea x) := by
  apply algebraic_minimum_of_fixed F _ x hx hm
  intro D i k
  have hn (j : ι) (l : Fin 2) : D (F.normal j 0 l) = 0 := by
    obtain ⟨q,hq⟩ := hr j l
    rw [hq,rational_zero]
  have incident (j : ι) (h : dot (F.p i) (F.u j) = dot (F.p j) (F.u j)) :
      F.slope j (velocity D (F.p i)) = 0 := by
    have hpos := (F.interior_iff _).mp ho j
    have hs : F.slack j 0 = dot (F.p j) (F.u j) := by simp [Fan.slack,dot]
    have scale (v : Plane) : dot v (F.normal j 0) = (F.slack j 0)⁻¹ * dot v (F.u j) := by
      simp [dot,Fan.normal]
      ring
    have he : dot (F.p i) (F.normal j 0) = 1 := by
      rw [scale,h,← hs,inv_mul_cancel₀ hpos.ne']
    have he' : dot (velocity D (F.p i)) (F.normal j 0) = 0 := by
      rw [← show D (dot (F.p i) (F.normal j 0)) = dot (velocity D (F.p i)) (F.normal j 0) by
        simp [dot,Derivation.leibniz,hn,velocity,mul_comm],he,Derivation.map_one_eq_zero]
    rw [scale] at he'
    exact neg_eq_zero.mpr ((mul_eq_zero.mp he').resolve_left (inv_ne_zero hpos.ne'))
  have h₁ : dot (F.p i) (F.u (F.prev i)) = dot (F.p (F.prev i)) (F.u (F.prev i)) := by
    simpa only [F.ends] using F.face (F.prev i)
  exact congrFun (F.independent _ i (incident _ h₁) (incident _ rfl)) k

end PolarVolumes.Special
end
