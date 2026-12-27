import Results.HAtlasKoszul
import Results.HAtlasLevel
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral.Intrinsic
open Area Transverse Set Filter Patch Levi Moment
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical
open Levi.Kaehler

set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 18000
variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q R : Patch v)


variable (a : U) (e : Coord ≃L[ℝ] Domain)

def IsCoefficient (x u v b : Domain) : Prop :=
  let g := levelMetric c cov hp P a e
  ∀ w : Domain, 2 * g x b w =
      fderiv ℝ (fun s => g s v w) x u +
      fderiv ℝ (fun s => g s u w) x v -
      fderiv ℝ (fun s => g s u v) x w

def projected (x u v : Domain) : W :=
  let L := liftChart c cov hp P a e
  let f := c.choose ∘ P.write
  proj f (eulerMap (P.velocities z)) (L x) (accelerate f L x u v)

theorem projected_tangent (x u v : Domain) :
    projected c cov hp P a e x u v ∈ Kaehler.tangent (c.choose ∘ P.write)
      (liftChart c cov hp P a e x) := by
    let L := liftChart c cov hp P a e
    let f := c.choose ∘ P.write
    let A := eulerMap (P.velocities z)
    let C := projected c cov hp P a e x u v
    have hc : L x ∈ cylinder := lift_cyl c cov hp P a e x
    change fderiv ℝ f (L x) C = 0
    have hr : fderiv ℝ f (L x) (A (L x)) = 2 * f (L x) :=
      P.radial_df z c.choose (fun _ h => smooth_potential c P h) c.choose_spec.2.2.1 _ hc
    simp only [C,projected]
    change fderiv ℝ f (L x) (proj f A (L x) _) = 0
    rw [proj,map_sub,map_smul,hr,smul_eq_mul,rat,div_mul_cancel₀ _
      (show 2 * f (L x) ≠ 0 from (lift_unit c cov hp P a e x).trans_ne one_ne_zero),sub_self]

theorem coefficient_iff (x u v b : Domain) :
    IsCoefficient c cov hp P a e x u v b ↔
    fderiv ℝ (liftChart c cov hp P a e) x b = projected c cov hp P a e x u v := by
  let L := liftChart c cov hp P a e
  let f := c.choose ∘ P.write
  let A := eulerMap (P.velocities z)
  let D := fderiv ℝ L x
  let C := projected c cov hp P a e x u v
  have hc : L x ∈ cylinder := lift_cyl c cov hp P a e x
  have hs : ContDiffAt ℝ 4 f (L x) := (smooth_potential c P hc).of_le (by simp)
  have hL : ContDiffAt ℝ 2 L x := (lift_smooth c cov hp P a e).contDiffAt.of_le (by simp)
  have hE := P.chart_radial_metric z c.choose (fun _ h => smooth_potential c P h)
    c.choose_spec.2.2.1 c.choose_spec.2.1 _ hc
  have hT (w : Domain) : fderiv ℝ f (L x) (D w) = 0 :=
    (le_of_eq (lift_tangent c cov hp P a e x)) (LinearMap.mem_range_self D.toLinearMap w)
  have hC : fderiv ℝ f (L x) C = 0 := projected_tangent c cov hp P a e x u v
  have hpair (w : Domain) :
      2 * normalizedMetric f (L x) C (D w) =
      fderiv ℝ (fun s => levelMetric c cov hp P a e s v w) x u +
      fderiv ℝ (fun s => levelMetric c cov hp P a e s u w) x v -
      fderiv ℝ (fun s => levelMetric c cov hp P a e s u v) x w := by
    have he : ∀ y, normalizedMetric f (L x) (A (L x)) y = fderiv ℝ f (L x) y := hE.1
    exact (congrArg ((2:ℝ) * ·) (proj_pairing A he (hT w) (accelerate f L x u v))).trans
      (pull_koszul hL hs (matrix_pos c P hc) u v w)
  constructor
  · intro h
    have hg (w : Domain) : normalizedMetric f (L x) (D b) (D w) =
        normalizedMetric f (L x) C (D w) :=
      mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) ((h w).trans (hpair w).symm)
    change D b = C
    by_contra hn
    have hp' := (normalized_positive (hs.of_le (by norm_num)) (matrix_pos c P hc) _
      (sub_ne_zero.mpr hn)).1
    have ht : D b - C ∈ Kaehler.tangent f (L x) := by
      change fderiv ℝ f (L x) (D b - C) = 0
      rw [map_sub,hT,hC,sub_self]
    obtain ⟨w,hw⟩ := (le_of_eq (lift_tangent c cov hp P a e x).symm) ht
    change D w = D b - C at hw
    have hv := hg w
    rw [hw] at hv
    rw [map_sub (normalizedMetric f _),sub_apply,hv,sub_self] at hp'
    exact lt_irrefl _ hp'
  · intro hb w
    change 2 * normalizedMetric f (L x) (D b) (D w) = _
    rw [show D b = C from hb]
    exact hpair w

theorem coefficient_unique (x u v : Domain) :
    ∃! b, IsCoefficient c cov hp P a e x u v b := by
  obtain ⟨b,hb⟩ := (le_of_eq (lift_tangent c cov hp P a e x).symm)
    (projected_tangent c cov hp P a e x u v)
  have iff' := coefficient_iff c cov hp P a e x u v
  refine ⟨b,(iff' b).mpr hb,fun y hy => ?_⟩
  exact lift_injective c cov hp P a e x (((iff' y).mp hy).trans hb.symm)

#print axioms coefficient_unique


end PolarVolumes.Analytic.LinkIntegral.Intrinsic
