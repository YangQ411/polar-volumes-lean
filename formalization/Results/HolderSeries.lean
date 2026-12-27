import Results.HolderScales
import Mathlib.Analysis.Normed.Group.InfiniteSum
noncomputable section
namespace PolarVolumes.Schauder
open Filter Topology Finset

theorem scales {α : ℝ} (hα : 0 < α) (h : α < 1) :
    let q := ((2:ℝ)^α)⁻¹
    0 < q ∧ q < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n d, 0 ≤ d →
      (∑ j ∈ range n, cost q d j) ≤ C * d^α := by
  intro q
  have h₂ : 1 < (2:ℝ)^α := Real.one_lt_rpow (by norm_num) hα
  have h₃ : (2:ℝ)^α < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) h
  have hq : 0 < q := by unfold q; positivity
  have he : q * (2:ℝ)^α = 1 := inv_mul_cancel₀ (by linarith)
  have hq1 : q < 1 := by nlinarith
  have hq2 : 0 < 2*q-1 := by nlinarith
  let B := (2*q-1)⁻¹
  let D := (1-q)⁻¹
  let C := (D+B)/q
  have hb : 0 < B := inv_pos.mpr hq2
  have hd : 0 < D := inv_pos.mpr (by linarith)
  have hc : 0 < C := div_pos (by linarith) hq
  have hB : 2*q*B = 1+B := by unfold B; nlinarith [mul_inv_cancel₀ hq2.ne']
  have hD : (1-q)*D = 1 := mul_inv_cancel₀ (by linarith)
  have hC : q*C = D+B := by unfold C; field_simp
  refine ⟨hq,hq1,C,hc,fun n d hd' => ?_⟩
  refine (cost_sum α q B C hα hq he hb hc hB D hd hD hC n d hd').trans ?_
  have h₀ : 0 ≤ min 1 d := le_min zero_le_one hd'
  exact (sub_le_self _ (mul_nonneg hb.le h₀)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h₀ (min_le_right ..) hα.le) hc.le)

variable {X : Type} [MetricSpace X]

def Bound (s : Set X) (α M : ℝ) (f : X → ℝ) :=
  (∀ x ∈ s, |f x| ≤ M) ∧ ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ M * dist x y ^ α

theorem sum_holder {α : ℝ} (hα : 0 < α) (h : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Set X) (M : ℝ) (_ : 0 ≤ M) (f : ℕ → X → ℝ),
      (∀ n x, x ∈ s → |f n x| ≤ M * (((2:ℝ)^α)⁻¹)^n) →
      (∀ n x, x ∈ s → ∀ y ∈ s, (2:ℝ)^n * dist x y ≤ 1 →
        |f n x - f n y| ≤ M * (((2:ℝ)^α)⁻¹)^n * (2^n * dist x y)) →
      (∀ x ∈ s, Summable fun n => f n x) ∧
      Bound s α (C*M) (fun x => ∑' n, f n x) := by
  let q := ((2:ℝ)^α)⁻¹
  obtain ⟨hq,hq',C,hC,hcost⟩ := scales hα h
  have hs := summable_geometric_of_lt_one hq.le hq'
  have hsmall : 0 < 1-q := by linarith
  refine ⟨(1-q)⁻¹+2*C,by positivity,?_⟩
  intro s M hM f hsize hdiff
  have summ (x) (hx : x ∈ s) : Summable fun n => f n x :=
    Summable.of_norm_bounded (hs.mul_left M) (fun n => by
      rw [Real.norm_eq_abs]; exact hsize n x hx)
  refine ⟨summ,fun x hx => ?_,fun x hx y hy => ?_⟩
  · rw [← Real.norm_eq_abs]
    have hbound (n : ℕ) : ‖f n x‖ ≤ M*q^n := by rw [Real.norm_eq_abs]; exact hsize n x hx
    have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg (f n x)) hbound (hs.mul_left M)
    refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hbound (hs.mul_left M)).trans ?_)
    rw [tsum_mul_left,tsum_geometric_of_lt_one hq.le hq']
    change M * (1-q)⁻¹ ≤ _
    nlinarith
  · let d := dist x y
    change ∀ n x, x ∈ s → |f n x| ≤ M * q ^ n at hsize
    change ∀ n x, x ∈ s → ∀ y ∈ s, (2:ℝ)^n * dist x y ≤ 1 → |f n x - f n y| ≤ M * q^n * (2^n * dist x y) at hdiff
    have b (n : ℕ) : |f n x - f n y| ≤ 2*M * cost q d n := by
      have hn := hsize n x hx
      have hn' := hsize n y hy
      unfold cost
      by_cases z : (2:ℝ)^n * d ≤ 1
      · rw [min_eq_right z]
        have ha : 0 ≤ M * q^n * (2^n*d) := le_trans (abs_nonneg _) (hdiff n x hx y hy z)
        linarith only [hdiff n x hx y hy z,ha]
      · rw [min_eq_left (le_of_not_ge z)]
        linarith only [abs_sub (f n x) (f n y),hn,hn']
    have hpart (n : ℕ) :
        |∑ j ∈ range n, (f j x - f j y)| ≤ ((1-q)⁻¹+2*C)*M*d^α := by
      refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun j _ => b j)).trans ?_)
      rw [← Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left (hcost n d dist_nonneg) (by positivity : 0 ≤ 2*M)
      have h2 : 0 ≤ (1-q)⁻¹*M*d^α := by
        have : 0 < 1-q := by linarith
        have hd : 0 ≤ d := dist_nonneg
        positivity
      linarith
    exact le_of_tendsto (((summ x hx).hasSum.sub (summ y hy).hasSum).tendsto_sum_nat.abs)
      (Eventually.of_forall hpart)

#print axioms sum_holder
end PolarVolumes.Schauder
