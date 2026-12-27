import Results.CWeakRotation
import Results.SmoothTest
import Mathlib.Geometry.Manifold.PartitionOfUnity
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Rotation
open Area MeasureTheory Set Filter Metric TopologicalSpace Dirichlet
open scoped Topology ContDiff Matrix
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000

variable {T : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane} {s : Set Plane} {θ : Z → ℝ}

def embed (p : Axis.XY) : Z := ![(p.1 : ℂ), (p.2 : ℂ)]
def axes (z : Z) : Axis.XY := (y z 0,y z 1)
def coords (T : Plane ≃ₗ[ℝ] Plane) (q₀ q : Plane) : Axis.XY :=
  (corner T q₀ q 0,corner T q₀ q 1)

lemma embed_smooth : ContDiff ℝ ∞ embed := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact Complex.ofRealCLM.contDiff.comp contDiff_snd

lemma axes_smooth : ContDiff ℝ ∞ axes :=
  ((contDiff_pi.mp y_smooth) 0).prodMk ((contDiff_pi.mp y_smooth) 1)

lemma axes_closed (z : Z) : axes z ∈ Axis.closedQ :=
  ⟨y_quadrant z 0,y_quadrant z 1⟩

lemma coords_smooth (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) : ContDiff ℝ ∞ (coords T q₀) := by
  have h : ContDiff ℝ ∞ (corner T q₀) := T.toContinuousLinearEquiv.contDiff.comp
    (contDiff_id.sub contDiff_const)
  exact ((contDiff_pi.mp h) 0).prodMk ((contDiff_pi.mp h) 1)

lemma coords_eq (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (z : Z) :
    coords T q₀ (liftPoint T q₀ z) = axes z := by
  simp [coords,corner_lift,axes]

lemma orbit {z w : Z} (h : ∀ i, ‖z i‖ = ‖w i‖) : ∃ t : Tor, rot t z = w := by
  have hh (i) : ∃ t : Circle, (t : ℂ) * z i = w i := by
    by_cases hz : z i = 0
    · have hw : w i = 0 := norm_eq_zero.mp (by rw [← h,hz,norm_zero])
      exact ⟨1,by simp [hz,hw]⟩
    have he : ‖w i / z i‖ = 1 := by
      rw [norm_div,← h,div_self (norm_ne_zero_iff.mpr hz)]
    exact ⟨⟨_,mem_sphere_zero_iff_norm.mpr he⟩,div_mul_cancel₀ (w i) hz⟩
  choose t ht using hh
  exact ⟨t,funext ht⟩

lemma avg_eq (θ : Z → ℝ) {z w : Z} (h : ∀ i, ‖z i‖ = ‖w i‖) :
    avg θ z = avg θ w := by
  obtain ⟨t,rfl⟩ := orbit h
  exact (avg_rot θ z t).symm

lemma even_axes (θ : Z → ℝ) : Axis.parity (avg θ ∘ embed) := by
  constructor <;> intro a b <;> apply avg_eq <;> intro i <;>
    fin_cases i <;> simp [embed]

lemma recover (θ : Z → ℝ) (z : Z) : Axis.down (avg θ ∘ embed) (axes z) = avg θ z := by
  have h (i : Fin 2) : 2 * Real.sqrt (y z i) = ‖z i‖ := by
    rw [y,radius,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
      show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    ring
  apply avg_eq
  intro i
  fin_cases i <;> simp [embed,axes,h]

theorem cutoff (hs : IsOpen s) (ht : Test (domain T q₀ s) θ) :
    ∃ χ : Plane → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ s ∧
      ∀ z, χ (liftPoint T q₀ z) * avg θ z = avg θ z := by
  have h := avg_test ht
  let K := liftPoint T q₀ '' tsupport (avg θ)
  have hk : IsCompact K := (show IsCompact (tsupport (avg θ)) from h.compact).image
    (lift_smooth T q₀).continuous
  have hi : K ⊆ s := Set.image_subset_iff.mpr h.inside
  obtain ⟨U,hu,hku,hus,_⟩ := exists_open_between_and_isCompact_closure hk hs hi
  obtain ⟨χ,hχ,_,he,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤) hu hk.isClosed hku
  refine ⟨χ,hχ,by rw [tsupport,he]; exact hus,?_⟩
  intro z
  by_cases hz : avg θ z = 0
  · simp [hz]
  rw [(h1 _).mp (show liftPoint T q₀ z ∈ K from ⟨z,subset_tsupport _ hz,rfl⟩),one_mul]

#print axioms recover
#print axioms cutoff
end PolarVolumes.LocalLift.Sobolev.Rotation