import Results.RealSolution
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
namespace PolarVolumes.Transverse
open Area ReebSlice Comparison Truncation GoodCone Set MeasureTheory ConeHessian
open PentagonToric (Vec)
open scoped ENNReal Real

/-- First take the derivative in the standard logarithmic coordinates. -/
def euclideanGrad (f : Space → ℝ) (x : Space) : Space :=
  fun i => direct f (axis i) x

/-- The dual lattice measure uses height first. -/
def heightFirst : Space ≃ᵐ (ℝ × Plane) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2

theorem preserve_height : MeasurePreserving heightFirst :=
  volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2

theorem reorder (f : Space → ℝ) :
    heightFirst ∘ euclideanGrad f = gradient f := by
  funext x
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> rfl

theorem gradient_matrix (f : Space → ℝ) (hf : Differentiable ℝ (euclideanGrad f)) (x : Space) :
    LinearMap.toMatrix' (fderiv ℝ (euclideanGrad f) x).toLinearMap = hessian f x := by
  ext i j
  have ha : Pi.single j (1 : ℝ) = axis j := by
    funext k
    simp [Pi.single_apply,axis,eq_comm]
  have hc : HasDerivAt (fun t : ℝ => x + t • axis j) (axis j) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (axis j)).const_add x)
  have he := (hf x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
  rw [LinearMap.toMatrix'_apply,ha]
  exact (hasDerivAt_pi.mp he i).deriv.symm

theorem gradient_det (f : Space → ℝ) (hf : Differentiable ℝ (euclideanGrad f)) (x : Space) :
    (fderiv ℝ (euclideanGrad f) x).det = (hessian f x).det := by
  rw [← gradient_matrix f hf,LinearMap.det_toMatrix']

def hessianMeasure (f : Space → ℝ) : Measure Space :=
  volume.withDensity fun x => ENNReal.ofReal (hessian f x).det

theorem map_hessian (f : Space → ℝ) (hf : Differentiable ℝ (euclideanGrad f))
    (hd : ∀ x, 0 < (hessian f x).det) (hi : Function.Injective (gradient f)) :
    (hessianMeasure f).map (gradient f) = volume.restrict (range (gradient f)) := by
  have hin : Function.Injective (euclideanGrad f) := by
    intro x y he
    apply hi
    rw [← reorder]
    exact congrArg heightFirst he
  have hm := map_withDensity_abs_det_fderiv_eq_addHaar (f := euclideanGrad f)
    (f' := fderiv ℝ (euclideanGrad f)) volume nullMeasurableSet_univ
    (fun x _ => (hf x).hasFDerivAt.hasFDerivWithinAt) hin.injOn
  simp only [Measure.restrict_univ,image_univ,gradient_det f hf,abs_of_pos (hd _)] at hm
  rw [← reorder,← Measure.map_map heightFirst.measurable hf.continuous.measurable,
    hessianMeasure,hm,range_comp]
  have he := heightFirst.restrict_map volume (heightFirst '' range (euclideanGrad f))
  rw [preserve_height.map_eq,Set.preimage_image_eq _ heightFirst.injective] at he
  exact he.symm

variable {φ : Plane → ℝ} {q : Plane → Plane} {H : Plane → Mat}

theorem positive_det (c : SecondOrder φ q H)
    (hp : ∀ s, ∀ a : Plane, a ≠ 0 → 0 < dot (step (H s) a) a)
    (z : Plane) (x : Space) : 0 < (hessian (cone z φ) x).det := by
  have pos (s : Plane) : 0 < (H s).det := by
    have h0 : 0 < H s 0 0 := by
      have h := hp s ![1,0] (fun h => by simpa using congrFun h 0)
      simpa [step,dot] using h
    let a : Plane := ![-H s 0 1,H s 0 0]
    have hn : a ≠ 0 := fun h => h0.ne' (congrFun h 1)
    have he : dot (step (H s) a) a = H s 0 0 * (H s).det := by
      simp [a,step,dot,Matrix.det_fin_two]
      ring
    exact pos_of_mul_pos_right (he ▸ hp s a hn) h0.le
  rw [cone_determinant c]
  exact div_pos (mul_pos (Real.exp_pos _) (pos _)) (by norm_num)

theorem differentiable_gradient (c : SecondOrder φ q H)
    (hφ : Differentiable ℝ φ) (hq : Differentiable ℝ q) (z : Plane) :
    Differentiable ℝ (euclideanGrad (cone z φ)) := by
  apply differentiable_pi.mpr
  intro i
  simp only [euclideanGrad,cone_direct c]
  have ht : Differentiable ℝ (transverse z) := by
    apply differentiable_pi.mpr
    intro k
    fin_cases k <;> simp [transverse] <;> fun_prop
  unfold cone ConeHessian.slope dot
  fun_prop

variable {ι : Type} (v : ι → Vec)

theorem dual_convex : Convex ℝ (dual v) := by
  intro x hx y hy a b ha hb _ i
  have h : form (v i) (a • x + b • y) = a * form (v i) x + b * form (v i) y := by
    simp [form]
    ring
  rw [h]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

theorem dual_boundary_null : volume (frontier (dual v)) = 0 :=
  (dual_convex v).addHaar_frontier ((volume : Measure ℝ).prod (volume : Measure Plane))

theorem restrict_dual : volume.restrict (interior (dual v)) = volume.restrict (dual v) := by
  apply Measure.restrict_congr_set
  rw [ae_eq_set,sdiff_eq_empty.mpr interior_subset,measure_empty]
  exact ⟨rfl,measure_mono_null (sdiff_subset_sdiff subset_closure (Subset.refl _))
    (dual_boundary_null v)⟩

theorem grad_measurable (f : Space → ℝ) (hf : Differentiable ℝ (euclideanGrad f)) :
    Measurable (gradient f) := by
  rw [← reorder]
  exact heightFirst.measurable.comp hf.continuous.measurable

variable [Fintype ι] [Nonempty ι] (F : Fan ι)
  (hv : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
  (c : SecondOrder φ q H)
  (hp : ∀ s, ∀ a : Plane, a ≠ 0 → 0 < dot (step (H s) a) a)
  (hφ : Differentiable ℝ φ) (hdq : Differentiable ℝ q)

def logCut (z : Plane) (φ : Plane → ℝ) := {x : Space | cone z φ x ≤ 1/2}

include hv c hp hφ hdq

/-- The actual Hessian determinant in log coordinates pushes forward to
dual lattice Lebesgue measure, including the null boundary. -/
theorem gradient_pushforward (z : Plane) (hz : z ∈ interior F.body)
    (hq : range q = interior (body v z)) :
    (hessianMeasure (cone z φ)).map (gradient (cone z φ)) = volume.restrict (dual v) := by
  rw [map_hessian _ (differentiable_gradient c hφ hdq z) (positive_det c hp z)
    (gradient_injective c hp z),full_gradient F v hv c z hz hq,restrict_dual]

theorem cut_pushforward (z : Plane) (hz : z ∈ interior F.body)
    (hq : range q = interior (body v z)) :
    ((hessianMeasure (cone z φ)).restrict (logCut z φ)).map (gradient (cone z φ)) =
      volume.restrict (metricCut F z) := by
  let S := {u : ℝ × Plane | pairing (direction z) u ≤ 1/2}
  have hs : MeasurableSet S := by
    apply IsClosed.measurableSet
    apply isClosed_le _ continuous_const
    unfold pairing
    fun_prop
  have he : logCut z φ = gradient (cone z φ) ⁻¹' S := by
    ext x
    simp only [logCut,mem_ofPred_eq,mem_preimage,S,pairing_direction c]
  have hc : metricCut F z = S ∩ dual v := by
    rw [← cut_eq F v hv z,inter_comm]
    rfl
  rw [he,← Measure.restrict_map (grad_measurable _ (differentiable_gradient c hφ hdq z)) hs,
    gradient_pushforward v F hv c hp hφ hdq z hz hq,Measure.restrict_restrict hs,hc]

theorem cut_mass (z : Plane) (hz : z ∈ interior F.body)
    (hq : range q = interior (body v z)) :
    hessianMeasure (cone z φ) (logCut z φ) = volume (metricCut F z) := by
  have h := congrArg (fun μ : Measure (ℝ × Plane) => μ univ)
    (cut_pushforward v F hv c hp hφ hdq z hz hq)
  simpa only [Measure.map_apply (grad_measurable _ (differentiable_gradient c hφ hdq z))
    MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] using h

theorem angular_factor (z : Plane) (hz : z ∈ interior F.body)
    (hq : range q = interior (body v z)) :
    6 * (2*π)^3 * (hessianMeasure (cone z φ) (logCut z φ)).toReal / π^3 =
      2 * F.polarArea z / 27 := by
  rw [cut_mass v F hv c hp hφ hdq z hz hq]
  exact metric_factor F z hz

/-- Three angular coordinates of period 2π, with overlaps removed at the endpoint. -/
def angles : Set Space := Set.pi univ fun _ => Ico 0 (2*π)

omit hv c hp hφ hdq in
theorem angle_volume : (volume angles).toReal = (2*π)^3 := by
  have h : (fun _ : Fin 3 => (0:ℝ)) ≤ fun _ => 2*π := by intro i; dsimp; positivity
  simpa [angles] using Real.volume_pi_Ico_toReal h

/-- Real product measure in log-radius and angular coordinates with the
actual determinant of the Hessian in the logarithmic variable. -/
def denseMeasure (z : Plane) (φ : Plane → ℝ) : Measure (Space × Space) :=
  (hessianMeasure (cone z φ)).prod volume

theorem dense_angle_mass (z : Plane) (hz : z ∈ interior F.body)
    (hq : range q = interior (body v z)) :
    (denseMeasure z φ (logCut z φ ×ˢ angles)).toReal =
      (2*π)^3 * (volume (metricCut F z)).toReal := by
  rw [denseMeasure,Measure.prod_prod,cut_mass v F hv c hp hφ hdq z hz hq,
    ENNReal.toReal_mul,angle_volume,mul_comm]

theorem dense_ratio (z : Plane) (hz : z ∈ interior F.body)
    (hq : range q = interior (body v z)) :
    6 * (denseMeasure z φ (logCut z φ ×ˢ angles)).toReal / π^3 =
      2 * F.polarArea z / 27 := by
  rw [dense_angle_mass v F hv c hp hφ hdq z hz hq,← mul_assoc]
  exact metric_factor F z hz

omit hv hp hφ hdq in
theorem equation_density (z : Plane) (C : ℝ)
    (he : ∀ s, (H s).det = C * Real.exp (-3*φ s)) :
    hessianMeasure (cone z φ) =
      volume.withDensity (fun x : Space => ENNReal.ofReal (C / 9 * Real.exp (x 2))) := by
  unfold hessianMeasure
  simp_rw [(cone_equation c z C).mp he]

theorem equation_cut (z : Plane) (hz : z ∈ interior F.body)
    (hq : range q = interior (body v z))
    (C : ℝ) (he : ∀ s, (H s).det = C * Real.exp (-3*φ s)) :
    ((volume.withDensity fun x : Space => ENNReal.ofReal (C / 9 * Real.exp (x 2))).restrict
      (logCut z φ)).map (gradient (cone z φ)) = volume.restrict (metricCut F z) := by
  rw [← equation_density c z C he]
  exact cut_pushforward v F hv c hp hφ hdq z hz hq

#print axioms gradient_matrix
#print axioms map_hessian
#print axioms positive_det
#print axioms dual_boundary_null
#print axioms gradient_pushforward
#print axioms cut_pushforward
#print axioms dense_ratio
#print axioms equation_cut
omit c hp hφ hdq
namespace Solution

/-- The fixed log-coordinate measure arising from the normalized plane equation. -/
def normalized : Measure Space :=
  volume.withDensity fun x => ENNReal.ofReal (Real.exp (x 2))

omit hv [Nonempty ι] [Fintype ι] in
theorem normalized_density {U : Set Plane} (S : Solution U) (z : Plane) :
    hessianMeasure (cone z S.potential) = normalized := by
  unfold hessianMeasure normalized
  simp_rw [S.cone_density]

theorem normalized_pushforward (z : Plane) (hz : z ∈ interior F.body)
    (S : Solution (interior (body v z))) :
    (normalized.restrict (logCut z S.potential)).map (gradient (cone z S.potential)) =
      volume.restrict (metricCut F z) := by
  simpa [normalized] using equation_cut v F hv S.second_scaled S.positive_scaled
    S.differentiable_potential S.differentiable_grad z hz S.range_grad 9 S.equation_scaled

theorem normalized_mass (z : Plane) (hz : z ∈ interior F.body)
    (S : Solution (interior (body v z))) :
    (normalized.prod volume) (logCut z S.potential ×ˢ angles) =
      volume (metricCut F z) * ENNReal.ofReal ((2*π)^3) := by
  have ha : volume angles = ENNReal.ofReal ((2*π)^3) := by
    unfold angles
    rw [Real.volume_pi_Ico, ENNReal.ofReal_pow (by positivity : 0 ≤ 2*π)]
    simp
  rw [Measure.prod_prod,← normalized_density S z,
    cut_mass v F hv S.second_scaled S.positive_scaled
      S.differentiable_potential S.differentiable_grad z hz S.range_grad,ha]

theorem normalized_finite (z : Plane) (hz : z ∈ interior F.body)
    (S : Solution (interior (body v z))) :
    (normalized.prod volume) (logCut z S.potential ×ˢ angles) < ∞ := by
  rw [normalized_mass v F hv z hz S,metric_eq]
  exact ENNReal.mul_lt_top (cone_finite _ _ hz _ (by norm_num)) ENNReal.ofReal_lt_top

theorem normalized_ratio (z : Plane) (hz : z ∈ interior F.body)
    (S : Solution (interior (body v z))) :
    6 * ((normalized.prod volume) (logCut z S.potential ×ˢ angles)).toReal / π^3 =
      2 * F.polarArea z / 27 := by
  rw [← normalized_density S z]
  exact dense_ratio v F hv S.second_scaled S.positive_scaled S.differentiable_potential
    S.differentiable_grad z hz S.range_grad

#print axioms normalized_density
#print axioms normalized_pushforward
#print axioms normalized_mass
#print axioms normalized_finite
#print axioms normalized_ratio
end Solution
end PolarVolumes.Transverse

