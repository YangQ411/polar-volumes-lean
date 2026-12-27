import Results.EinsteinSection
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ENNReal Classical

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q : Patch v) (a : U)
    (e : Coord ≃L[ℝ] Domain)

/-- Gram matrix in any differentiable reparametrization of the chart. -/
def reparamGram (A : Domain → Domain) (x : Domain) : Matrix Index Index ℝ :=
  Matrix.of fun i j => levelMetric c cov hp P a e (A x)
    (fderiv ℝ A x (frame i)) (fderiv ℝ A x (frame j))

/-- The criterion is local in each level chart. The same measure must work in every
injective differentiable reparametrization, including orientation reversals. -/
def RiemannianMeasure (ν : Measure (level c.choose)) : Prop :=
  ∀ (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)
    (B : Set (level c.choose)), MeasurableSet B → B ⊆ (chart c cov hp P a).source →
    ∀ (A : Domain → Domain) (V : Set Domain), MeasurableSet V → InjOn A V →
      (∀ x ∈ V, DifferentiableAt ℝ A x) → A '' V = e '' (chart c cov hp P a '' B) →
      ν B = ∫⁻ x in V, ENNReal.ofReal (Real.sqrt (reparamGram c cov hp P a e A x).det)

theorem density_pull (A : Domain → Domain) {x : Domain}
    (hA : DifferentiableAt ℝ A x) :
    Real.sqrt (reparamGram c cov hp P a e A x).det =
    weight (normalizedMetric (c.choose ∘ P.write)) (liftChart c cov hp P a e ∘ A) x := by
  unfold weight
  rw [fderiv_comp x (lift_diff c cov hp P a e _) hA]
  rfl

theorem reparam_id (x : Domain) :
    reparamGram c cov hp P a e id x = levelGram c cov hp P a e x := by
  unfold reparamGram
  rw [fderiv_id]
  rfl

variable {ν : Measure (level c.choose)}

theorem riemannian_isLevelVolume (h : RiemannianMeasure c cov hp ν) :
    IsLevelVolume c cov hp ν := by
  intro Q b d B hB hsub
  let C := chart c cov hp Q b
  have hm : MeasurableSet (d '' (C '' B)) := by
    apply d.toHomeomorph.measurableEmbedding.measurableSet_image'
    have hf (y : Coord) : y ∈ C.target := chart_full c cov hp Q b y
    have hc : Continuous C.symm := continuous_iff_continuousAt.mpr fun y =>
      C.symm.continuousAt (hf y)
    have he : C '' B = C.symm ⁻¹' B := by
      ext y
      constructor
      · rintro ⟨u,hu,rfl⟩
        change C.symm (C u) ∈ B
        rwa [C.left_inv (hsub hu)]
      exact fun h => ⟨_,h,C.right_inv (hf y)⟩
    rw [he]
    exact hB.preimage hc.measurable
  rw [h Q b d B hB hsub id _ hm (injOn_id _) (fun _ _ => differentiableAt_id) (image_id _)]
  simp_rw [reparam_id,levelWeight_eq]
  rfl

theorem riemannian_of_level (h : IsLevelVolume c cov hp ν) :
    RiemannianMeasure c cov hp ν := by
  intro Q b d B hB hsub A V hm hi hd he
  rw [h Q b d B hB hsub,← he]
  unfold levelWeight
  rw [weight_image _ _ _ hm hi hd (fun _ _ => lift_diff c cov hp Q b d _)]
  exact setLIntegral_congr_fun hm fun x hx =>
    congrArg ENNReal.ofReal (density_pull c cov hp Q b d A (hd x hx)).symm

theorem riemannian_measure :
    RiemannianMeasure c cov hp (levelMeasure c P) :=
  riemannian_of_level c cov hp (volume_local c cov hp P)

theorem borelLevel : (inferInstance : MeasurableSpace (level c.choose)) =
    borel (level c.choose) := BorelSpace.measurable_eq

variable [Nonempty ι] (F : Fan ι)

omit [Nonempty ι] in
theorem riemannian_unique {r d : ℕ} (hs : EinsteinSection c cov hp F r d) :
    ∃! ν, RiemannianMeasure c cov hp ν := by
  obtain ⟨μ,hμ,hu⟩ := hs.1.2.1
  exact ⟨μ,riemannian_of_level c cov hp hμ,fun _ h => hu _ (riemannian_isLevelVolume c cov hp h)⟩

#print axioms riemannian_unique
#print axioms riemannian_measure

end PolarVolumes.Analytic.LinkIntegral
