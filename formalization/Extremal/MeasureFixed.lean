import Geo.Singular
import Geo.TransportAlign
noncomputable section
namespace Extremal.Mass
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter Module Geo Geo.Transport Geo.Forward
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold Matrix
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 3500
open P2B P3A


theorem involution {n : Z 3} (hn : Primitive n) :
    wind n π ≠ 1 ∧ wind n π * wind n π = 1 := by
  constructor
  · intro e
    have u : IsUnit (2:ℤ) := hn 2 (fun i => by
      obtain ⟨a,ha⟩ := Circle.exp_eq_one.mp (congrFun e i)
      refine ⟨a,?_⟩
      have h : (n i:ℝ) = 2 * a := mul_left_cancel₀ Real.pi_pos.ne' (by
        change π * (n i:ℝ) = (a:ℝ) * (2 * π) at ha
        rw [ha]
        ring)
      exact_mod_cast h)
    norm_num [Int.isUnit_iff] at u
  · funext i
    change Circle.exp (π*(n i:ℝ)) * Circle.exp (π*(n i:ℝ)) = 1
    rw [← Circle.exp_add]
    exact Circle.exp_eq_one.mpr ⟨n i,by ring⟩

open P3
variable {X Z' V : Type} [TopologicalSpace X] [MulAction T X]
  [ConnectedSpace X] [T2Space X] [ContinuousSMul T X] [FaithfulSMul T X]
  [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [ChartedSpace Z' X]
  [IsManifold 𝓘(ℝ,Z') ∞ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {t : T} (e : Window Z' X V) (hs : Joint X Z')

include hs in
theorem fixed_jet (p : X) (hp : p ∈ e.c.source)
    (h : t • p = p) (ht : t ≠ 1) (h2 : t*t = 1) :
    e.push e t p ≠ 1 := by
  intro hf
  let A := Forward.atlas hs
  let d := Window.std Z' p
  have hd : p ∈ d.c.source := A.mem p
  have he : t • p ∈ e.c.source := by rwa [h]
  have eq : jet A p t = 1 := by
    change d.push d t p = 1
    have s := d.pushAfter d e hd hs (show t • p ∈ d.c.source by rwa [h]) he
    have a := d.pushBefore e e hd hp hs he
    rw [h,← a,hf] at s
    ext v
    exact (d.left e hd hp).injective (DFunLike.congr_fun s v)
  let K : Set T := {1,t}
  have full := compact_rigidity A K ((Set.finite_singleton t).insert 1).isCompact
    (by simp [K,h2]) p (by simp [K,h]) (by
      have he1 : jet A p 1 = 1 := by
        have hh : loc (A.c p) (1:T) =ᶠ[𝓝 (A.c p p)] id := by
          filter_upwards [(A.c p).open_target.mem_nhds ((A.c p).map_source (A.mem p))] with z hz
          simp [loc,(A.c p).right_inv hz]
        change fderiv ℝ (loc (A.c p) (1:T)) _ = 1
        rw [hh.fderiv_eq,fderiv_id]
        rfl
      simp [K,he1,eq])
  exact ht (eq_of_smul_eq_smul (α:=X) (fun x => (full t (by simp [K]) x).trans (one_smul _ x).symm))

include hs in
theorem fixed_square (p : X) (hp : p ∈ e.c.source)
    (h : t • p = p) (h2 : t*t = 1) (x : V) :
    e.push e t p (e.push e t p x) = x := by
  have hrun : HasFDerivAt (e.run e t) (e.push e t p) (e.c p) :=
    e.runDiff e hp hs (by rwa [h])
  have eq : e.run e t (e.c p) = e.c p := by rw [Window.run,e.c.left_inv hp,h]
  have hs' : HasFDerivAt (e.run e t) (e.push e t p) (e.run e t (e.c p)) := by rw [eq]; exact hrun
  have hw : e.run e t ∘ e.run e t =ᶠ[𝓝 (e.c p)] id := by
    have he : t • e.c.symm (e.c p) ∈ e.c.source := by rwa [e.c.left_inv hp,h]
    filter_upwards [e.c.open_target.mem_nhds (e.c.map_source hp),
      (continuousAt_const.smul (e.c.continuousAt_symm (e.c.map_source hp)))
        (e.c.open_source.mem_nhds he)] with z hz htz
    change t • e.c.symm z ∈ e.c.source at htz
    simp only [Function.comp_apply,Window.run,e.c.left_inv htz,← mul_smul,h2,
      one_smul,e.c.right_inv hz,id_eq]
  exact DFunLike.congr_fun ((hs'.comp _ hrun).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq hw)) x

include hs in
theorem fixed_null [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (ht : t ≠ 1) (h2 : t*t = 1) {B : Set X}
    (hb : B ⊆ e.c.source) (fix : ∀ p ∈ B, t • p = p) :
    μ (e.c '' B) = 0 := by
  let f := fun z => (2:ℝ)⁻¹ • (z + e.run e t z)
  let df := fun z => (2:ℝ)⁻¹ • ((1:V →L[ℝ] V) + fderiv ℝ (e.run e t) z)
  have eq : f '' (e.c '' B) = e.c '' B := by
    apply Set.EqOn.image_eq_self
    rintro _ ⟨p,hp,rfl⟩
    unfold f Window.run
    rw [e.c.left_inv (hb hp),fix _ hp,← two_smul ℝ,inv_smul_smul₀ (by norm_num)]
    rfl
  rw [← eq]
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := df) μ
  · rintro _ ⟨p,hp,rfl⟩
    have a := e.runDiff e (hb hp) hs (t:=t) (by rw [fix p hp];exact hb hp)
    exact (((hasFDerivAt_id _).add a).const_smul ((2:ℝ)⁻¹)).hasFDerivWithinAt
  rintro _ ⟨p,hp,rfl⟩
  let L := e.push e t p
  have ne : L ≠ 1 := fixed_jet e hs p (hb hp) (fix _ hp) ht h2
  have hL (u : V) : L (L u) = u := fixed_square e hs p (hb hp) (fix _ hp) h2 u
  have hh : ¬ Function.Injective (df (e.c p)).toLinearMap := by
    intro hi
    apply ne
    ext u
    apply hi
    change (2:ℝ)⁻¹ • (L u + L (L u)) = (2:ℝ)⁻¹ • (u + L u)
    rw [hL,add_comm]
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (fun h => hh (LinearMap.ker_eq_bot.mp h))
