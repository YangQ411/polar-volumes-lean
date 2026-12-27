import Results.HomogeneousInverse
import Mathlib.Topology.ContinuousMap.Bounded.Normed
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7000
variable {V : Set Z}

open BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2400000
abbrev Perturbation := Option Idx → Option Idx → Z →ᵇ ℝ
abbrev Mult (V : Set Z) := Scalar V →L[ℝ] Scalar V

theorem multiply_clm (ho : IsOpen V) :
    ∃ L : (Z →ᵇ ℝ) →L[ℝ] Mult V, ∀ c u,
      ⇑(L c u) =ᵐ[volume.restrict V] fun z => c z * u z := by
  choose T hT using fun c : Z →ᵇ ℝ =>
    multiplier ho c c.continuous.continuousOn (M:=‖c‖) (fun x _ => c.norm_coe_le_norm x)
  let L : (Z →ᵇ ℝ) →ₗ[ℝ] Mult V :=
    { toFun := T
      map_add' := by
        intro c d
        apply ContinuousLinearMap.ext
        intro u
        apply Lp.ext
        refine (hT (c+d) u).trans (EventuallyEq.trans ?_ (Lp.coeFn_add (T c u) (T d u)).symm)
        filter_upwards [hT c u,hT d u] with z hc hd
        rw [Pi.add_apply,hc,hd]
        exact add_mul (c z) (d z) (u z)
      map_smul' := by
        intro a c
        apply ContinuousLinearMap.ext
        intro u
        apply Lp.ext
        refine (hT (a • c) u).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul a (T c u)).symm)
        filter_upwards [hT c u] with z hc
        rw [Pi.smul_apply,hc]
        exact mul_assoc a (c z) (u z) }
  have hb (c : Z →ᵇ ℝ) : ‖L c‖ ≤ 1 * ‖c‖ := by
    rw [one_mul]
    apply (T c).opNorm_le_bound (norm_nonneg _) 
    intro u
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hT c u] with z hz
    rw [hz,norm_mul]
    exact mul_le_mul_of_nonneg_right (c.norm_coe_le_norm _) (norm_nonneg _)
  exact ⟨L.mkContinuous 1 hb,hT⟩

def delta (A : Perturbation) (u v : Ambient V) : ℝ :=
  ∑ i, ∑ j, ∫ z in V, (v i z * A i j z) * u j z

def correction (L : (Z →ᵇ ℝ) →L[ℝ] Mult V) (A : Perturbation) : Form V :=
  ∑ i, ∑ j, piece i j (L (A i j))

lemma correction_val {L : (Z →ᵇ ℝ) →L[ℝ] Mult V}
    (hL : ∀ c u, ⇑(L c u) =ᵐ[volume.restrict V] fun z => c z * u z)
    (A : Perturbation) (u : Ambient V) (v : zeroSpace V) :
    correction L A u v = delta A u v.val := by
  simp only [correction,delta,sum_apply,piece_val]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hL (A i j) (u j)] with z hz
  rw [hz,Real.inner_apply]
  ring

lemma correction_zero (L : (Z →ᵇ ℝ) →L[ℝ] Mult V) : correction L 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  simp [correction,piece_val]

abbrev SmoothFamily {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (b : Z → X →L[ℝ] H →L[ℝ] ℝ) :=
  ContDiffAt ℝ 6 b 0

def pairY (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] : Y →L[ℝ] Y →L[ℝ] ℝ :=
  innerSL ℝ

lemma family_aux {X H Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (L : (Z →ᵇ ℝ) →L[ℝ] Y →L[ℝ] Y)
    (p : Option Idx → X →L[ℝ] Y) (q : Option Idx → H →L[ℝ] Y)
    (b : X →L[ℝ] H →L[ℝ] ℝ) {A : Z → Perturbation}
    (hA : ∀ i j, ContDiffAt ℝ 6 (fun h => A h i j) 0) :
    ContDiffAt ℝ 6 (fun h => b + ∑ i, ∑ j,
      ((ContinuousLinearMap.compL ℝ H Y ℝ).flip (q i)).comp
        ((pairY Y).comp ((L (A h i j)).comp (p j)))) 0 := by
  refine contDiffAt_const.add (ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ => ?_)))
  have ht : ContDiffAt ℝ 6 (fun h => L (A h i j)) 0 := L.contDiff.contDiffAt.comp _ (hA i j)
  exact contDiffAt_const.clm_comp
    (contDiffAt_const.clm_comp (ht.clm_comp contDiffAt_const))

lemma correction_smooth (L : (Z →ᵇ ℝ) →L[ℝ] Mult V) (b : Form V) {A : Z → Perturbation}
    (hA : ∀ i j, ContDiffAt ℝ 6 (fun h => A h i j) 0) :
    SmoothFamily (X:=Ambient V) (H:=↥(zeroSpace V)) (fun h => b + correction L (A h)) :=
  family_aux (X:=Ambient V) (H:=↥(zeroSpace V)) (Y:=Scalar V)
    L component (fun i => (component i).comp (zeroSpace V).subtypeL) b hA

#print axioms multiply_clm
#print axioms correction_smooth
/-- Fix the physical elliptic block and permit bounded coefficient variations
including a spatially varying mass multiplier. The smooth inverse and its
translation derivative bounds are conclusions. -/
theorem shifted_variation {C : Z → Block} {M a s : ℝ}
    (ho : IsOpen V) (hb : ∀ x ∈ V, |first x| ≤ 1)
    (hc : SmoothCoeff V C) (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M)
    (hel : ∀ z ∈ V, ∀ v : Idx → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    (hs : 4*|s| < a) {A : Z → Perturbation} (h0 : A 0 = 0)
    (hA : ∀ i j, ContDiffAt ℝ 6 (fun h => A h i j) 0) :
    ∃ K : Z → Ambient V →L[ℝ] zeroSpace V, ContDiffAt ℝ 6 K 0 ∧
      (∀ᶠ h in 𝓝 (0:Z), ∀ (u : Ambient V) (v : zeroSpace V), v = K h u ↔
        ∀ y : zeroSpace V, value C s (u+v.val) y.val + delta (A h) (u+v.val) y.val = 0) ∧
      (∀ n : ℕ, n ≤ 6 → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ambient V,
        ‖iteratedFDeriv ℝ n (fun h => K h u) 0‖ ≤ C * ‖u‖) ∧
      ∀ (u : Ambient V) (G : Scalar V), WeakDiv C (fun i => u (some i)) G →
        (∀ᵐ z ∂volume.restrict V, G z = -s * u none z) → K 0 u = 0 := by
  obtain ⟨b,he⟩ := bounded_form ho C s hc hM
  obtain ⟨L,hL⟩ := multiply_clm ho
  let F := fun h => b + correction L (A h)
  have hF := correction_smooth L b hA
  have hZ : F 0 = b := by
    unfold F
    rw [h0,correction_zero]
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hco : IsCoercive ((F 0).comp (zeroSpace V).subtypeL) := by
    rw [hZ]
    exact coercive ho hb hc hM hel hs he
  obtain ⟨K,hK,hq,hd⟩ := variation (P:=Z) (X:=Ambient V) (H:=↥(zeroSpace V)) (zeroSpace V).subtypeL F hco hF
  refine ⟨K,hK,?_,hd,?_⟩
  · filter_upwards [hq] with h hh
    intro u v
    rw [hh u v]
    apply forall_congr'
    intro y
    change b (u+v.val) y + correction L (A h) (u+v.val) y = 0 ↔ _
    rw [he,correction_val hL]
  intro u G hd hr
  have heq := extend_weak he hd hr
  symm
  apply (hq.self_of_nhds u 0).mpr
  intro y
  simp [hZ,heq]

#print axioms shifted_variation

end PolarVolumes.LocalLift.Sobolev.Dirichlet
