import Mathlib.FieldTheory.Differential.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
open scoped Differential
open TrivSqZeroExt IntermediateField
noncomputable section
namespace PolarVolumes.Fields

open MvPolynomial

/-- Existence of an arbitrary velocity on the generators of a rational
function field. Lift X_i ↦ X_i + ε v_i to the localization. -/
theorem rationalVelocity {ι : Type*} (K : Type*) [Field K]
    [Algebra (MvPolynomial ι ℚ) K] [IsFractionRing (MvPolynomial ι ℚ) K] (v : ι → K) :
    ∃ D : Differential K, ∀ i : ι,
      D.deriv (algebraMap (MvPolynomial ι ℚ) K (X i)) = v i := by
  let a := algebraMap (MvPolynomial ι ℚ) K
  let g : MvPolynomial ι ℚ →+* DualNumber K :=
    eval₂Hom ((inlHom K K).comp (a.comp C)) (fun i => inl (a (X i)) + inr (v i))
  let pr := (fstHom K K K).toRingHom
  have h0 : pr.comp g = a := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change (g (C r)).fst = _
      simp [g]
    · intro i
      change (g (X i)).fst = _
      simp [g]
  have hu : ∀ y : nonZeroDivisors (MvPolynomial ι ℚ), IsUnit (g y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    change pr.comp g y ≠ 0
    rw [h0]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.property
  let h : K →+* DualNumber K := IsLocalization.lift hu
  have h1 : pr.comp h = RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι ℚ))
    apply RingHom.ext
    intro x
    change pr (IsLocalization.lift (S := K) hu (algebraMap _ _ x)) = a x
    rw [IsLocalization.lift_eq]
    exact DFunLike.congr_fun h0 x
  have hfst (x : K) : (h x).fst = x := DFunLike.congr_fun h1 x
  let d : K →ₗ[ℤ] K :=
    (sndHom K K).toAddMonoidHom.toIntLinearMap.comp h.toAddMonoidHom.toIntLinearMap
  have hl : ∀ x y, d (x*y) = x • d y + y • d x := by
    intro x y
    change (h (x*y)).snd = x * (h y).snd + y * (h x).snd
    rw [map_mul, DualNumber.snd_mul, hfst, hfst, mul_comm (h x).snd]
  refine ⟨⟨Derivation.mk' d hl⟩, ?_⟩
  intro i
  change (IsLocalization.lift (S := K) hu (algebraMap _ _ (X i))).snd = _
  rw [IsLocalization.lift_eq]
  simp [g]

variable {E : Type*} [Field E]

def slack (u v x y : E) := 1 - u*x - v*y
def polar (u v x y : E) : E × E := (u / slack u v x y, v / slack u v x y)
def det {R : Type*} [CommRing R] (p q : R × R) : R := p.1*q.2 - p.2*q.1

variable {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
def twiceArea {R : Type*} [CommRing R] (q : ι → R × R) := ∑ i, det (q i) (q (σ i))
def moment {R : Type*} [CommRing R] (q : ι → R × R) (j : R × R → R) :=
  ∑ i, det (q i) (q (σ i)) * (j (q i) + j (q (σ i)))

section
variable [Differential E]

/-- Differentiate the moving polar vertex in a common direction (r,s).
No restriction on derivatives of the critical coordinates is needed. -/
theorem velocity (u v x y r s : E) (hu : u′ = r) (hv : v′ = s)
    (h : slack u v x y ≠ 0) :
    let q := polar u v x y
    let t := r*x + s*y
    let z := q.1 * (x′ + t*x) + q.2 * (y′ + t*y)
    (q.1)′ = r*(1 + q.1*x + q.2*y) + t*q.1 + q.1*z ∧
    (q.2)′ = s*(1 + q.1*x + q.2*y) + t*q.2 + q.2*z := by
  have hd : (slack u v x y)′ = -(u*x′ + x*r) - (v*y′ + y*s) := by
    simp only [slack, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul,
      zero_sub, hu, hv]
  dsimp only [polar]
  rw [Derivation.leibniz_div, Derivation.leibniz_div, hd, hu, hv]
  simp only [smul_eq_mul]
  constructor <;> field_simp <;> unfold slack <;> ring

theorem edgeVelocity (x y r s : E) (p q : E × E)
    (h : ∀ w ∈ ({p,q} : Set (E × E)),
      let t := r*x + s*y
      let z := w.1 * (x′ + t*x) + w.2 * (y′ + t*y)
      (w.1)′ = r*(1 + w.1*x + w.2*y) + t*w.1 + w.1*z ∧
      (w.2)′ = s*(1 + w.1*x + w.2*y) + t*w.2 + w.2*z) :
    let t := r*x + s*y
    (det p q)′ = det (r,s) q - det (r,s) p + 3*t*det p q +
      (x′ + t*x)*(det p q*(p.1+q.1)) + (y′ + t*y)*(det p q*(p.2+q.2)) := by
  obtain ⟨hp₁,hp₂⟩ := h p (by simp)
  obtain ⟨hq₁,hq₂⟩ := h q (by simp)
  dsimp only [det]
  rw [map_sub, Derivation.leibniz, Derivation.leibniz, hp₁,hp₂,hq₁,hq₂]
  simp only [smul_eq_mul]
  ring

theorem areaVelocity (u v : ι → E) (x y r s : E)
    (hu : ∀ i, (u i)′ = r) (hv : ∀ i, (v i)′ = s)
    (h : ∀ i, slack (u i) (v i) x y ≠ 0) :
    let q := fun i => polar (u i) (v i) x y
    let t := r*x + s*y
    (twiceArea σ q)′ = 3*t*twiceArea σ q +
      (x′ + t*x)*moment σ q Prod.fst + (y′ + t*y)*moment σ q Prod.snd := by
  intro q t
  have edge (i : ι) := edgeVelocity x y r s (q i) (q (σ i)) (by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact velocity _ _ _ _ _ _ (hu i) (hv i) (h i)
    · exact velocity _ _ _ _ _ _ (hu (σ i)) (hv (σ i)) (h (σ i)))
  unfold twiceArea moment
  rw [map_sum]
  simp_rw [edge, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have he := Equiv.sum_comp σ (fun i => det (r,s) (q i))
  rw [he, sub_self, zero_add]

end
variable {K : Type*} [Field K] [CharZero K] [Algebra K E] [FiniteDimensional K E]

/-- A finite extension in characteristic zero has compatible derivations on
each intermediate field. This recovers a logarithmic derivative inside K(f). -/
theorem recover (K : Type*) [Field K] [CharZero K] [Algebra K E] [FiniteDimensional K E]
    [Differential K] [Differential E] [DifferentialAlgebra K E]
    (z f : E) (hf : f ≠ 0) (hd : f′ = 3*z*f) : z ∈ K⟮f⟯ := by
  let B := K⟮f⟯
  let a : B := ⟨f, mem_adjoin_simple_self K f⟩
  have hm : f′ ∈ B := by
    have hc := Differential.algHom_deriv' B.val B.val.injective a
    change (B.val a)′ ∈ B
    rw [← hc]
    exact (a′).property
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have he : z = f′ / (3*f) := by rw [hd]; field_simp
  rw [he]
  exact B.div_mem hm (B.mul_mem (by simp) a.property)

/-- Coordinates of two independent columns in the full labeled parameter field. -/
def param (K : Type*) [Field K] [Algebra (MvPolynomial (ι × Bool) ℚ) K] (j : Bool) (i : ι) : K :=
  algebraMap _ K (X (i,j) : MvPolynomial (ι × Bool) ℚ)

variable [Algebra (MvPolynomial (ι × Bool) ℚ) K] [IsFractionRing (MvPolynomial (ι × Bool) ℚ) K]

/-- No fixed directions, no assumptions on the derivatives of x or y. The
finite extension may be any ambient field containing the generic point. -/
theorem recoverDirection (x y : E) (r s : K) :
    let u := fun i : ι => algebraMap K E (param K false i)
    let v := fun i : ι => algebraMap K E (param K true i)
    let q := fun i : ι => polar (u i) (v i) x y
    let f := twiceArea σ q / 2
    (∀ i, slack (u i) (v i) x y ≠ 0) →
    moment σ q Prod.fst = 0 → moment σ q Prod.snd = 0 → f ≠ 0 →
    algebraMap K E r * x + algebraMap K E s * y ∈ K⟮f⟯ := by
  intro u v q f hs h₁ h₂ hf
  obtain ⟨D, hD⟩ := rationalVelocity K (fun i : ι × Bool => if i.2 then s else r)
  let _ : Differential K := D
  let _ : Differential E := Differential.differentialFiniteDimensional K E
  let _ : DifferentialAlgebra K E := Differential.differentialAlgebraFiniteDimensional
  have hu (i : ι) : (u i)′ = algebraMap K E r := by
    unfold u
    rw [deriv_algebraMap]
    exact congrArg (algebraMap K E) (hD (i,false))
  have hv (i : ι) : (v i)′ = algebraMap K E s := by
    unfold v
    rw [deriv_algebraMap]
    exact congrArg (algebraMap K E) (hD (i,true))
  apply recover K _ f hf
  have hd := areaVelocity σ u v x y _ _ hu hv hs
  change (twiceArea σ q)′ = _ at hd
  change (twiceArea σ q)′ = 3*(algebraMap K E r*x+algebraMap K E s*y)*twiceArea σ q +
    _ * moment σ q Prod.fst + _ * moment σ q Prod.snd at hd
  rw [h₁,h₂,mul_zero,mul_zero,add_zero,add_zero] at hd
  unfold f
  rw [Derivation.leibniz_div_const _ _ _ (by rw [show (2:E) = 1+1 by norm_num, map_add]; simp), hd, smul_eq_mul]
  ring

theorem valueMem (K : Type*) [Field K] [Algebra K E] (x y : E) (u v : ι → K) :
    let q := fun i => polar (algebraMap K E (u i)) (algebraMap K E (v i)) x y
    twiceArea σ q / 2 ∈ adjoin K ({x,y} : Set E) := by
  intro q
  let B := adjoin K ({x,y} : Set E)
  have hx : x ∈ B := subset_adjoin K _ (by simp)
  have hy : y ∈ B := subset_adjoin K _ (by simp)
  have hq (i : ι) : (q i).1 ∈ B ∧ (q i).2 ∈ B := by
    have hu := B.algebraMap_mem (u i)
    have hv := B.algebraMap_mem (v i)
    have hs := B.sub_mem (B.sub_mem B.one_mem (B.mul_mem hu hx)) (B.mul_mem hv hy)
    exact ⟨B.div_mem hu hs,B.div_mem hv hs⟩
  apply B.div_mem
  · apply B.sum_mem
    intro i _
    exact B.sub_mem (B.mul_mem (hq i).1 (hq _).2) (B.mul_mem (hq i).2 (hq _).1)
  · simp

theorem criticalValueField (K : Type*) [Field K] [CharZero K] [Algebra K E]
    [FiniteDimensional K E] [Algebra (MvPolynomial (ι × Bool) ℚ) K]
    [IsFractionRing (MvPolynomial (ι × Bool) ℚ) K] (x y : E) :
    let u := fun i : ι => algebraMap K E (param K false i)
    let v := fun i : ι => algebraMap K E (param K true i)
    let q := fun i : ι => polar (u i) (v i) x y
    let f := twiceArea σ q / 2
    (∀ i, slack (u i) (v i) x y ≠ 0) →
    moment σ q Prod.fst = 0 → moment σ q Prod.snd = 0 → f ≠ 0 →
    adjoin K ({x,y} : Set E) = K⟮f⟯ := by
  intro u v q f hs h₁ h₂ hf
  apply le_antisymm
  · have hx : x ∈ K⟮f⟯ := by
      simpa only [map_zero,map_one,one_mul,zero_mul,add_zero] using
        recoverDirection σ x y (1:K) 0 hs h₁ h₂ hf
    have hy : y ∈ K⟮f⟯ := by
      simpa only [map_zero,map_one,one_mul,zero_mul,zero_add] using
        recoverDirection σ x y (0:K) 1 hs h₁ h₂ hf
    rw [adjoin_le_iff]
    exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  · rw [adjoin_le_iff, Set.singleton_subset_iff]
    exact valueMem σ K x y (param K false) (param K true)

end PolarVolumes.Fields
