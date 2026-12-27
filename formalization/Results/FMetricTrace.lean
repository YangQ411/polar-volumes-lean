import Results.FMetricGradient
import Results.FLimitLip
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000
variable {U : Patch}


open PathCompact Expo Schauder

def diagSum (m : Metric U) : Fn U := m.G 0 0 + m.G 1 1

theorem diag_real (m : Metric U) : star (diagSum m) = diagSum m := by
  have h (i : Ix) : star (m.G i i) = m.G i i :=
    congrArg (fun M : Mat U => M i i) m.sym
  rw [diagSum,star_add,h,h]

theorem diag_value (m : Metric U) (f : Z4 → ℝ)
    (he : ∀ (y : U.dom) i j, ev y (m.G i j) = OpenPath.matrix (complexHess f y) j i)
    (y : U.dom) :
    (fullTrace f y : ℂ) = 4 * fn (diagSum m) y := by
  rw [← ev_fn,diagSum,map_add,he,he]
  simp [OpenPath.matrix,complexHess,OpenPath.levi,fullTrace,
    Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

theorem diag_grad (m : Metric U) {K C : ℝ} (hb : m.Bounds K) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (x : U.dom) (hc : ∀ i j k, ‖ev x (m.Γ i j k)‖ ≤ C) :
    ‖fderiv ℝ (fn (diagSum m)) x‖ ≤ 8*(4*K*C) := by
  have b (i j : Ix) : ‖ev x (D i (m.G j j))‖ ≤ 2*(K*C) := by
    change ‖ev x (dm i m.G j j)‖ ≤ _
    rw [m.dG i,Matrix.mul_apply,Fin.sum_univ_two,map_add,map_mul,map_mul,two_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add <;> rw [norm_mul] <;>
      exact mul_le_mul ((hb x).2.2.1 _ _) (hc _ _ _) (norm_nonneg _) hK
  apply gradient_bound _ _ (diag_real m) (by positivity)
  intro i
  rw [diagSum,map_add,map_add]
  exact (norm_add_le _ _).trans ((add_le_add (b i 0) (b i 1)).trans_eq (by ring))

theorem bounded_trace (m : Metric U) (f : Z4 → ℝ) {K C : ℝ}
    (hb : m.Bounds K) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (he : ∀ (y : U.dom) i j, ev y (m.G i j) = OpenPath.matrix (complexHess f y) j i)
    {W : Set Z4} (hw : W ⊆ U.dom) (hconv : Convex ℝ W)
    (hc : ∀ x : U.dom, (x:Z4) ∈ W → ∀ i j k, ‖ev x (m.Γ i j k)‖ ≤ C) :
    BoundedLip W (max (8*K) (4*(8*(4*K*C)))) (fullTrace f) := by
  constructor
  · intro x hx
    let y : U.dom := ⟨x,hw hx⟩
    change ‖fullTrace f y‖ ≤ _
    rw [← Complex.norm_real,diag_value m f he y,norm_mul,← ev_fn,diagSum,map_add]
    norm_num
    have hg := (hb y).2.2.1
    left
    exact le_trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (hg 0 0) (hg 1 1))) (by norm_num))
      (show (4:ℝ)*(K+K) = 8*K by ring).le
  · intro x hx y hy
    have h := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => real_diff (diagSum m) (hw hz))
      (fun z hz => diag_grad m hb hK hC ⟨z,hw hz⟩ (hc ⟨z,hw hz⟩ hz)) hy hx
    rw [← Complex.norm_real,Complex.ofReal_sub,diag_value m f he ⟨x,hw hx⟩,
      diag_value m f he ⟨y,hw hy⟩,← mul_sub,norm_mul,dist_eq_norm]
    norm_num
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

#print axioms bounded_trace
end PolarVolumes.LocalLift.Calabi