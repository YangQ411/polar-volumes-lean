import Results.NewtonCoverUnit
import Results.PathInput
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input
open PentagonToric (Vec)
open scoped Topology
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 1000000

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {z : Plane}
  {A : Cover J Z4 Plane} {α : ℝ}

def Genuine (v : ι → Vec) (z : Plane) (A : Cover J Z4 Plane) : Prop :=
  (∀ j, ∃ s : Set Plane, IsOpen s ∧ ∃ d : LiftDomain v z s,
      A.U j = liftPoint d.T d.q₀ ⁻¹' s ∧ A.proj j = liftPoint d.T d.q₀) ∧
    range A.point = body v z

def descend (u : A.ZeroSpace α) (q : Plane) : ℝ := by
  classical
  exact if h : q ∈ range A.point then u.val.val.1 h.choose else 0

lemma descend_site (u : A.ZeroSpace α) (x : A.Site) :
    descend u (A.point x) = u.val.val.1 x := by
  have h : A.point x ∈ range A.point := mem_range_self x
  rw [descend,dite_eq_left h]
  exact u.property _ x h.choose_spec

lemma descend_bound (u : A.ZeroSpace α) (q : Plane) : ‖descend u q‖ ≤ ‖u‖ := by
  by_cases h : q ∈ range A.point
  · obtain ⟨x,rfl⟩ := h
    rw [descend_site]
    exact point_bound _ _
  · rw [descend,dite_eq_right h,norm_zero]
    exact norm_nonneg u

lemma Genuine.descent (H : Genuine v z A) (hα : 0 < α) (u : A.ZeroSpace α) :
    ContinuousOn (descend u) (body v z) := by
  intro q hq
  obtain ⟨x,rfl⟩ := show q ∈ range A.point from H.2.symm ▸ hq
  obtain ⟨s,ho,d,hd,hp⟩ := H.1 x.i
  have hq' : A.point x ∈ s := by
    have h := x.hx
    rw [hd] at h
    rw [Cover.point,hp]
    exact h
  let r := sectionPoint d.T d.q₀
  have hc : Continuous r := section_cont _ _
  have hcoord (y : Plane) (hy : y ∈ body v z) (hs : y ∈ s) :
      ∃ a : A.Site, a.i = x.i ∧ a.x = r y ∧ A.point a = y := by
    have ht : y ∈ sector d.T d.q₀ :=
      (show y ∈ s ∩ sector d.T d.q₀ from by
        rw [Patch.sector_eq v z d.patch s d.corner_in]; exact ⟨hs,hy⟩).2
    have he : liftPoint d.T d.q₀ (r y) = y := section_right _ _ ht
    have hm : r y ∈ A.U x.i := by rw [hd,mem_preimage,he]; exact hs
    refine ⟨⟨x.i,r y,hm⟩,rfl,rfl,?_⟩
    change A.proj x.i (r y) = y
    rw [hp,he]
  obtain ⟨a,ha,ha',he⟩ := hcoord (A.point x) hq hq'
  have ht : Tendsto (fun y => dist (r y) (r (A.point x))) (𝓝 (A.point x)) (𝓝 0) :=
    by simpa using (hc.dist (continuous_const (y:=r (A.point x)))).tendsto (A.point x)
  have ht' : Tendsto (fun y => ‖u‖ * dist (r y) (r (A.point x)) ^ α)
      (𝓝[body v z] (A.point x)) (𝓝 0) := by
    simpa using ((ht.rpow_const_nhds_zero hα).const_mul ‖u‖).mono_left
      (nhdsWithin_le_nhds (s:=body v z))
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hq')] with y hy hs
  obtain ⟨b,hb,hb',he'⟩ := hcoord y hy hs
  have e := A.holder u.val b a (hb.trans ha.symm)
  rw [hb',ha',← descend_site u,← descend_site u,he',he] at e
  rw [dist_eq_norm]
  exact e

#print axioms Genuine.descent

variable {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane}

lemma descend_add (u w : A.ZeroSpace α) (q : Plane) :
    descend (u+w) q = descend u q + descend w q := by
  by_cases h : q ∈ range A.point
  · obtain ⟨x,rfl⟩ := h
    rw [descend_site,descend_site,descend_site]
    rfl
  simp [descend,h]

lemma descend_smul (a : ℝ) (u : A.ZeroSpace α) (q : Plane) :
    descend (a • u) q = a * descend u q := by
  by_cases h : q ∈ range A.point
  · obtain ⟨x,rfl⟩ := h
    rw [descend_site,descend_site]
    rfl
  simp [descend,h]

theorem Genuine.bounded_mean (H : Genuine v z A) (hα : 0 < α)
    (T : Target (body v z)) (U : Primal (body v z) φ p) (V : Primal (body v z) φ₀ p₀) :
    ∃ m : A.ZeroSpace α →L[ℝ] ℝ, (∀ u, ‖m u‖ ≤ volume.real (body v z) * ‖u‖) ∧
      ∀ u, m u = ∫ x, descend u (p x) ∂jacMeasure p₀ := by
  let : IsFiniteMeasure (jacMeasure p₀) := ⟨by rw [V.total T]; exact T.compact.measure_lt_top⟩
  have hr (x : Plane) : p x ∈ body v z :=
    interior_subset (by rw [← U.image T]; exact mem_range_self x)
  have hi (u : A.ZeroSpace α) : Integrable (fun x => descend u (p x)) (jacMeasure p₀) :=
    Integrable.of_bound ((H.descent hα u).comp_continuous U.jac.continuous hr).aestronglyMeasurable
      ‖u‖ (Eventually.of_forall fun x => descend_bound u (p x))
  let m : A.ZeroSpace α →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∫ x, descend u (p x) ∂jacMeasure p₀
      map_add' := by
        intro u w
        simp only [descend_add,integral_add (hi u) (hi w)]
      map_smul' := by
        intro a u
        simp only [descend_smul,integral_const_mul,RingHom.id_apply,smul_eq_mul] }
  have hm (u : A.ZeroSpace α) : ‖m u‖ ≤ volume.real (body v z) * ‖u‖ := by
    have h := norm_integral_le_of_norm_le_const (μ:=jacMeasure p₀)
      (f:=fun x => descend u (p x)) (Eventually.of_forall fun x => descend_bound u (p x))
    rw [measureReal_def,V.total T,mul_comm] at h
    exact h
  have hc : Continuous m := by
    rw [continuous_iff_continuousAt]
    intro u
    have ht : Tendsto (fun w => ‖w-u‖) (𝓝 u) (𝓝 0) := by
      have hc₁ : Continuous (fun w : A.ZeroSpace α => w.val.val) :=
        continuous_subtype_val.comp continuous_subtype_val
      have hh : Continuous (fun w : A.ZeroSpace α => ‖w-u‖) :=
        (hc₁.sub (continuous_const (y:=u.val.val))).norm
      simpa using hh.tendsto u
    have ht' : Tendsto (fun w => volume.real (body v z) * ‖w-u‖) (𝓝 u) (𝓝 0) :=
      by simpa using ht.const_mul (volume.real (body v z))
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) ?_ ht'
    intro w
    have he : m w - m u = m (w-u) := by
      change (∫ x, descend w (p x) ∂jacMeasure p₀) - (∫ x, descend u (p x) ∂jacMeasure p₀) =
        ∫ x, descend (w-u) (p x) ∂jacMeasure p₀
      rw [← integral_sub (hi w) (hi u)]
      apply integral_congr_ae
      filter_upwards with x
      have hh : p x ∈ range A.point := by rw [H.2]; exact hr x
      obtain ⟨a,ha⟩ := hh
      rw [← ha,descend_site,descend_site,descend_site]
      rfl
    rw [dist_eq_norm,he]
    exact hm (w-u)
  let L : A.ZeroSpace α →L[ℝ] ℝ := ⟨m,hc⟩
  refine ⟨L,?_,?_⟩
  · intro u
    exact hm u
  · intro u
    rfl

theorem Genuine.bounded_jet_mean (H : Genuine v z A) (hα : 0 < α)
    (T : Target (body v z)) (U : Primal (body v z) φ p) (V : Primal (body v z) φ₀ p₀) :
    ∃ m : A.TwoSpace α →L[ℝ] ℝ, (∀ u, ‖m u‖ ≤ volume.real (body v z) * ‖A.inclusion α u‖) ∧
      ∀ u, m u = ∫ x, descend (A.inclusion α u) (p x) ∂jacMeasure p₀ := by
  obtain ⟨m,hm,he⟩ := H.bounded_mean hα T U V
  exact ⟨m.comp (A.inclusion α),fun u => hm (A.inclusion α u),fun u => he (A.inclusion α u)⟩

#print axioms Genuine.bounded_mean
#print axioms Genuine.bounded_jet_mean


theorem Genuine.normalized_mean (H : Genuine v z A) (hα : 0 < α)
    (T : Target (body v z)) (U : Primal (body v z) φ p) (V : Primal (body v z) φ₀ p₀) :
    ∃ (m : A.TwoSpace α →L[ℝ] ℝ) (e : A.TwoSpace α),
      (∀ u, ‖m u‖ ≤ volume.real (body v z) * ‖A.inclusion α u‖) ∧ ‖A.inclusion α e‖ ≤ 1 ∧ m e = volume.real (body v z) ∧ m e ≠ 0 ∧
      (∀ x, (A.inclusion α e).val.val.1 x = 1) ∧
      ∀ u, m u = ∫ x, descend (A.inclusion α u) (p x) ∂jacMeasure p₀ := by
  obtain ⟨m,hm,he⟩ := H.bounded_jet_mean hα T U V
  obtain ⟨e,hb,hc⟩ := one_jet A α
  have h (x : Plane) : descend (A.inclusion α e) (p x) = 1 := by
    have hx : p x ∈ body v z := interior_subset (by rw [← U.image T]; exact mem_range_self x)
    rw [← H.2] at hx
    obtain ⟨a,ha⟩ := hx
    rw [← ha,descend_site,hc]
  have ht : m e = volume.real (body v z) := by
    rw [he]
    simp_rw [h]
    rw [integral_const,smul_eq_mul,mul_one,measureReal_def,V.total T,measureReal_def]
  exact ⟨m,e,hm,hb,ht,ht.symm ▸ T.balanced.1.ne',hc,he⟩

theorem FiniteAtlas.spaces_mean (H : FiniteAtlas v z) (hα : 0 < α)
    (T : Target (body v z)) (U : Primal (body v z) φ p) (V : Primal (body v z) φ₀ p₀) :
    ∃ (J : Type) (_ : Finite J) (A : Cover J Z4 Plane), Genuine v z A ∧
      CompleteSpace (A.ZeroSpace α) ∧ CompleteSpace (A.TwoSpace α) ∧
      ∃ (m : A.TwoSpace α →L[ℝ] ℝ) (e : A.TwoSpace α),
      (∀ u, ‖m u‖ ≤ volume.real (body v z) * ‖A.inclusion α u‖) ∧ ‖A.inclusion α e‖ ≤ 1 ∧
      m e = volume.real (body v z) ∧ m e ≠ 0 ∧
      (∀ x, (A.inclusion α e).val.val.1 x = 1) ∧
      ∀ u, m u = ∫ x, descend (A.inclusion α u) (p x) ∂jacMeasure p₀ := by
  obtain ⟨J,hJ,A,hd,hr,hc⟩ := H.realized
  have ha : Genuine v z A := ⟨hd,hr⟩
  exact ⟨J,hJ,A,ha,(hc α).1,(hc α).2,ha.normalized_mean hα T U V⟩

#print axioms Genuine.normalized_mean
#print axioms FiniteAtlas.spaces_mean
end PolarVolumes.LocalLift