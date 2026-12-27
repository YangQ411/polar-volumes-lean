import Results.CAtlasLoad
import Results.RealizeMean
import Results.GraphInverse
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 12000
set_option synthInstance.maxHeartbeats 300000
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}
open Linearization Linearization.Model

theorem Genuine.load_norm (H : Genuine v z A) (hk : IsCompact (body v z))
    (ha : 0 < α) (g : A.ZeroSpace α) :
    ‖H.load hk ha g‖ ≤ Real.sqrt (volume.real (body v z)) * ‖g‖ := by
  have hbound := Lp.norm_le_mul_norm_of_ae_le_mul (f:=H.load hk ha g)
    (c:=‖g‖) (g:=Model.A hk one) (by
      filter_upwards [H.load_eq hk ha g,
        realize_ae hk tests.subtype (fun f => (tests_smooth f).continuous) one] with q he hu
      change Model.A hk one q = 1 at hu
      rw [he,hu,norm_one,mul_one]
      exact descend_bound g q)
  have h : ‖Model.A hk one‖^2 = volume.real (body v z) := by
    apply (realize_norm hk tests.subtype (fun u => (tests_smooth u).continuous) one).trans
    change (∫ _ in body v z, ‖(1:ℝ)‖^2) = _
    simp
  rw [← h,Real.sqrt_sq (norm_nonneg _),mul_comm]
  exact hbound

def Genuine.loadLinear (H : Genuine v z A) (hk : IsCompact (body v z)) (ha : 0 < α) :
    A.ZeroSpace α →ₗ[ℝ] Model.L (body v z) ℝ where
  toFun := H.load hk ha
  map_add' g h := by
    apply Lp.ext
    refine (H.load_eq hk ha _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [H.load_eq hk ha g,H.load_eq hk ha h,ae_restrict_mem hk.measurableSet]
      with q hg hh hq
    change descend (g+h) q = H.load hk ha g q + H.load hk ha h q
    rw [hg,hh]
    obtain ⟨x,rfl⟩ := show q ∈ range A.point from H.2.symm ▸ hq
    rw [descend_site,descend_site,descend_site]
    rfl
  map_smul' c g := by
    apply Lp.ext
    refine (H.load_eq hk ha _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
    filter_upwards [H.load_eq hk ha g,ae_restrict_mem hk.measurableSet] with q hg hq
    change descend (c • g) q = c • H.load hk ha g q
    rw [hg]
    obtain ⟨x,rfl⟩ := show q ∈ range A.point from H.2.symm ▸ hq
    rw [descend_site,descend_site]
    rfl

def boundedCLM {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →ₗ[ℝ] Y) (C : ℝ) (h : ∀ x, ‖L x‖ ≤ C * ‖x‖) : X →L[ℝ] Y :=
  L.mkContinuous C h

def Genuine.loadCLM (H : Genuine v z A) (hk : IsCompact (body v z)) (ha : 0 < α) :
    A.ZeroSpace α →L[ℝ] Model.L (body v z) ℝ :=
  by
    let L := H.loadLinear hk ha
    have hb (g : A.ZeroSpace α) : ‖L g‖ ≤ Real.sqrt (volume.real (body v z)) * ‖g‖ :=
      H.load_norm hk ha g
    let M := boundedCLM (X:=A.ZeroSpace α) (Y:=Model.L (body v z) ℝ) L (Real.sqrt (volume.real (body v z))) hb
    exact M

theorem Genuine.load_injective (H : Genuine v z A) (T : Target (body v z))
    (ha : 0 < α) : Function.Injective (H.loadCLM T.compact ha) := by
  intro g h e
  change H.load T.compact ha g = H.load T.compact ha h at e
  have he := H.load_eq T.compact ha g
  rw [e] at he
  have hk : body v z ⊆ closure (interior (body v z)) := by
    rw [T.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,T.inside⟩]
    exact subset_closure
  have heq := Measure.eqOn_of_ae_eq (he.symm.trans (H.load_eq T.compact ha h))
    (H.descent ha g) (H.descent ha h) hk
  apply Subtype.ext
  apply field_ext
  intro x
  have hx : A.point x ∈ body v z := by rw [← H.2]; exact mem_range_self x
  have h' := heq hx
  rwa [descend_site,descend_site] at h'

theorem Genuine.load_one (H : Genuine v z A) (hk : IsCompact (body v z))
    (ha : 0 < α) (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] ℂ) (hw : Continuous W)
    (e : A.ZeroSpace α) (he : ∀ x, e.val.val.1 x = 1) :
    H.loadCLM hk ha e = J hk W hw (unitTest hk W hw) := by
  apply Lp.ext
  refine (H.load_eq hk ha e).trans (EventuallyEq.trans ?_
    (realize_ae hk tests.subtype (fun f => (tests_smooth f).continuous) one).symm)
  filter_upwards [ae_restrict_mem hk.measurableSet] with q hq
  obtain ⟨x,rfl⟩ := show q ∈ range A.point from H.2.symm ▸ hq
  exact (descend_site e x).trans (he x)

#print axioms Genuine.load_norm
#print axioms Genuine.loadCLM
#print axioms Genuine.load_injective
#print axioms Genuine.load_one
end PolarVolumes.LocalLift
