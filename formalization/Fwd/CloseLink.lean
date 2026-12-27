import LinkTopology
import Fwd.FanMeasure

noncomputable section
namespace Fwd.CoverLink
open CategoryTheory P2T P2Link PolarVolumes PolarVolumes.Analytic
open PentagonToric (Vec)
open Area Moment Patch Transverse Set
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 400000

variable {ι : Type} {v : ι → Vec} {z : Plane} {Φ : target v → ℝ} (d : Section.Data z Φ)

def proj : C(target v, Section.level Φ) := ⟨Section.project d,Section.project_cont d⟩
def incl (Φ : target v → ℝ) : C(Section.level Φ,target v) := ⟨Subtype.val,continuous_subtype_val⟩

theorem retract : (proj d).comp (incl Φ) = ContinuousMap.id ↥(Section.level Φ) :=
  ContinuousMap.ext (Section.project_level d)

def radialH : ((incl Φ).comp (proj d)).Homotopy (ContinuousMap.id (target v)) where
  toFun p := radial z ((p.1.val - 1) * Section.time Φ p.2) p.2
  continuous_toFun := P2Q.contAlong (fun u : ℝ × target v => radial z u.1 u.2)
    (Section.time Φ) (Section.radial_cont v z) (Section.time_cont d)
  map_zero_left x := by
    change radial z ((0 - 1) * Section.time Φ x) x = radial z (-Section.time Φ x) x
    rw [zero_sub,neg_one_mul]
  map_one_left x := by
    change radial z ((1 - 1) * Section.time Φ x) x = x
    rw [sub_self,zero_mul,Section.radial_zero]

theorem radialFixed (t : unitInterval) (l : Section.level Φ) :
    radialH d (t,incl Φ l) = incl Φ l := by
  change radial z ((t.val - 1) * Section.time Φ l.val) l.val = l.val
  rw [Section.time_level,mul_zero,Section.radial_zero]

def radialEquiv : ContinuousMap.HomotopyEquiv (target v) ↥(Section.level Φ) where
  toFun := proj d
  invFun := incl Φ
  left_inv := ⟨radialH d⟩
  right_inv := by rw [retract]

def homIso (n : ℕ) : H n (target v) ≅ H n ↥(Section.level Φ) where
  hom := push n (proj d)
  inv := push n (incl Φ)
  hom_inv_id := by
    rw [← compose, ← unitMap]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom ((incl Φ).comp (proj d))) (g := TopCat.ofHom (ContinuousMap.id (target v)))
      (radialH d) (ModuleCat.of ℚ ℚ) n
  inv_hom_id := by rw [← compose, retract, unitMap]

variable [Fintype ι] {S : Solution (interior (body v z))}
  (c : ChartConclusion v z S) (cov : Covering v)

include cov in
theorem simply (ht : SimplyConnectedSpace (target v)) :
    SimplyConnectedSpace ↥(Section.level c.choose) :=
  (radialEquiv (Section.potential_data cov c)).symm.simplyConnectedSpace

include cov in
theorem transport (m' : ℕ) : betti (target v) m' ↔ betti ↥(Section.level c.choose) m' := by
  let e := (homIso (Section.potential_data cov c) 2).toLinearEquiv
  unfold betti
  change FiniteDimensional ℚ (H 2 (target v)) ∧ Module.finrank ℚ (H 2 (target v)) = m' ↔
    FiniteDimensional ℚ (H 2 ↥(Section.level (Section.potential c))) ∧
      Module.finrank ℚ (H 2 ↥(Section.level (Section.potential c))) = m'
  rw [e.finrank_eq]
  constructor
  · rintro ⟨h,r⟩
    exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,r⟩
  · rintro ⟨h,r⟩
    exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,r⟩

#check retract
#print axioms retract
#check radialH
#print axioms radialH
#check radialFixed
#print axioms radialFixed
#check radialEquiv
#print axioms radialEquiv
#check homIso
#print axioms homIso
#check simply
#print axioms simply
#check transport
#print axioms transport
end Fwd.CoverLink
