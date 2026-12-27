import Results.CAtlasBalls
import Results.CWeakPair
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter Matrix Metric
open scoped Topology
set_option maxHeartbeats 850000

lemma close_lower (B : Block) (hb : ∀ i j, |B i j| ≤ 1/8) (v : Idx → ℝ) :
    (1/2:ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((1+B) *ᵥ v) := by
  have h (i j) : -(v i * (B i j * v j)) ≤ (v i * v i + v j * v j) / 16 := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hb i j) (abs_nonneg _)) (abs_nonneg _))
    nlinarith [sq_nonneg (|v i| - |v j|),sq_abs (v i),sq_abs (v j)]
  have e : -(v ⬝ᵥ (B *ᵥ v)) ≤ (1/2:ℝ) * (v ⬝ᵥ v) := by
    simp only [dotProduct,mulVec,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans ?_
    simp only [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,← Finset.mul_sum]
    ring_nf
    exact le_rfl
  rw [add_mulVec,one_mulVec,dotProduct_add]
  linarith

theorem scaled_bounds {a : Z → Block} {x₀ : E} {S : M}
    (ha : smooth (transfer a) x₀) (he : S⁻¹ * transfer a x₀ * S⁻¹ = 1) (r : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), 4 * |ρ^2 * r| < 1/2 ∧
      (∀ z ∈ Dball 8, ∀ i j, |scaled a x₀ S ρ z i j| ≤ 2) ∧
      ∀ z ∈ Dball 8, ∀ v : Idx → ℝ, (1/2:ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (scaled a x₀ S ρ z *ᵥ v) := by
  let b := adjusted (transfer a) x₀ S
  have small : ∀ᶠ y in 𝓝 (0:E), ∀ i j, |b y i j| < 1/8 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    exact (adjusted_smooth ha S i j).continuousAt.abs.eventually (gt_mem_nhds (by simp [adjusted_zero he]))
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp small
  have hr : ∀ᶠ ρ in 𝓝 (0:ℝ), 4 * |ρ^2 * r| < 1/2 := by
    have h : Continuous (fun ρ : ℝ => 4 * |ρ^2 * r|) := by fun_prop
    exact (h.tendsto 0).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hr,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε),self_mem_nhdsWithin] with ρ hρ hε' (hp : 0 < ρ)
  have h (z : Z) (hz : z ∈ Dball 8) (i j : Idx) :
      |b (ρ • fourEquiv z) (index.symm i) (index.symm j)| ≤ 1/8 := by
    have e : ρ • fourEquiv z ∈ ball (0:E) ε := by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hp.le ((Deight (subset_closure hz)).trans
        (by norm_num))) hε'
    exact (hb e _ _).le
  refine ⟨hρ,?_,?_⟩
  · intro z hz i j
    change |(1:M) (index.symm i) (index.symm j) + b (ρ • fourEquiv z) (index.symm i) (index.symm j)| ≤ 2
    refine (abs_add_le _ _).trans ?_
    have hx := h z hz i j
    rw [Matrix.one_apply]
    split <;> norm_num <;> linarith
  intro z hz v
  have e : scaled a x₀ S ρ z = 1 + (b (ρ • fourEquiv z)).submatrix index.symm index.symm := by
    ext i j
    simp [scaled,b,Matrix.one_apply]
  rw [e]
  exact close_lower _ (h z hz) v
#print axioms scaled_bounds
end PolarVolumes.Schauder.Newton.Affine