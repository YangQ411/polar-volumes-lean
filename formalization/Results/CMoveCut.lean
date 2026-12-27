import Results.CMoveIdentify
import Mathlib.Geometry.Manifold.PartitionOfUnity
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff Matrix RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 7000
variable {V : Set Z} {χ : Z → ℝ}

variable {W : Set Z}

theorem interior_cutoff (ho : IsOpen V) (hk : IsCompact (closure W)) (hi : closure W ⊆ V) :
    ∃ χ, Test V χ ∧ ∀ z ∈ W, χ z = 1 := by
  obtain ⟨U,hu,hwu,huv,hcu⟩ := exists_open_between_and_isCompact_closure hk ho hi
  obtain ⟨χ,hχ,_,hs,h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n:=⊤) hu isClosed_closure hwu
  have he : tsupport χ = closure U := by rw [tsupport,hs]
  exact ⟨χ,⟨hχ,by rw [HasCompactSupport,he]; exact hcu,by rw [he]; exact huv⟩,fun x hx => (h1 x).mp (subset_closure hx)⟩

lemma times_smooth {v : Z → ℝ} (ht : Test V χ) (hv : ContDiff ℝ ∞ v) :
    Test V (fun z => χ z * v z) :=
  ⟨ht.smooth.mul hv,ht.compact.mul_right,tsupport_mul_subset_left.trans ht.inside⟩

lemma times_grad {v : Z → ℝ} (ht : Test V χ) (hv : ContDiff ℝ ∞ v) (i : Idx) (z : Z) :
    realGrad (fun y => χ y * v y) z i =
      χ z * realGrad v z i + realGrad χ z i * v z := by
  unfold realGrad
  rw [fderiv_fun_mul (ht.smooth.differentiable (by simp) z) (hv.differentiable (by simp) z)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem multiplied_test (ho : IsOpen V) (ht : Test V χ) {u : Ambient V} (hu : Approximable u) :
    ∃ v : zeroSpace V, (⇑(v.val none) =ᵐ[volume.restrict V] fun z => χ z * u none z) ∧
      ∀ i, ⇑(v.val (some i)) =ᵐ[volume.restrict V] fun z =>
        χ z * u (some i) z + realGrad χ z i * u none z := by
  obtain ⟨f,hf⟩ := hu
  obtain ⟨M,hM⟩ := ht.compact.exists_bound_of_continuous ht.smooth.continuous
  refine approx_core (fun n => times_smooth ht (hf.smooth n))
    (hf.mass.times ho ht.smooth.continuous hM) (fun i => ?_)
  obtain ⟨D,hD⟩ := (ht.partial i).compact.exists_bound_of_continuous (ht.partial i).smooth.continuous
  simp_rw [fun n => times_grad ht (hf.smooth n)]
  exact ((hf.grad i).times ho ht.smooth.continuous hM).add
    (hf.mass.times ho (ht.partial i).smooth.continuous hD)

theorem square_test (ho : IsOpen V) (ht : Test V χ) {u : Ambient V} (hu : Approximable u) :
    ∃ v : zeroSpace V, (⇑(v.val none) =ᵐ[volume.restrict V] fun z => χ z ^ 2 * u none z) ∧
      ∀ᵐ z ∂volume.restrict V, gradSlot v.val z =
        χ z ^ 2 • gradSlot u z + (2 * χ z * u none z) • realGrad χ z := by
  obtain ⟨v,hv,hd⟩ := multiplied_test ho (times_smooth ht ht.smooth) hu
  refine ⟨v,?_,?_⟩
  · simpa only [pow_two] using hv
  filter_upwards [ae_all_iff.mpr hd] with z hz
  funext i
  simp only [gradSlot,hz,times_grad ht ht.smooth,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms square_test

def cost (a M D s : ℝ) := 128 * (M * D)^2 + a * |s| * D^2

lemma cross_le (a M D t q x d c : ℝ) (hc : |c| ≤ M) (hd : |d| ≤ D) :
    -(a^2/8 * (q^2 * x^2)) - 8 * (M*D)^2 * t^2 ≤
      2 * a * q * t * (d * (c * x)) := by
  have he : |c*d| ≤ M * D := by
    rw [abs_mul]
    exact mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans hc)
  have hf : (c*d)^2 ≤ (M*D)^2 := by
    exact sq_le_sq.mpr (he.trans (le_abs_self _))
  nlinarith only [sq_nonneg (a*q*x + 8*(c*d)*t),mul_le_mul_of_nonneg_right hf (sq_nonneg t)]

lemma energy_le {a M D : ℝ} (ha : 0 < a) (s q t : ℝ) (hq : |q| ≤ D)
    (d g : Idx → ℝ) (hd : ∀ i, |d i| ≤ D) (B : Block)
    (hb : ∀ i j, |B i j| ≤ M) (hel : a * (g ⬝ᵥ g) ≤ g ⬝ᵥ B *ᵥ g) :
    (a^2/2) * (q^2 * ∑ j, g j ^ 2) ≤
      a * ((q^2 • g + (2*q*t) • d) ⬝ᵥ B *ᵥ g - s * ((q^2*t)*t)) +
        cost a M D s * t^2 := by
  have hcross := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
      cross_le a M D t q (g j) (d i) (B i j) (hb i j) (hd i)))
  have h1 : -(a^2/2 * (q^2 * ∑ j, g j ^ 2)) - 128 * (M*D)^2 * t^2 ≤
      2*a*q*t * (d ⬝ᵥ B *ᵥ g) := by
    simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Idx,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at hcross
    unfold Matrix.mulVec dotProduct
    linarith only [hcross]
  have hl := mul_le_mul_of_nonneg_left hel (show 0 ≤ a*q^2 by positivity)
  have hs : s*q^2 ≤ |s| * D^2 :=
    mul_le_mul (le_abs_self _) (sq_le_sq.mpr (hq.trans (le_abs_self _))) (sq_nonneg _) (abs_nonneg _)
  have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ a*t^2 by positivity)
  rw [show g ⬝ᵥ g = ∑ j, g j ^ 2 by simp [dotProduct,pow_two]] at hl
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,cost]
  linarith only [h1,hl,hs']

#print axioms energy_le

end PolarVolumes.LocalLift.Sobolev.Dirichlet
