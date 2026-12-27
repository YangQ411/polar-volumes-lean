import Results.PolygonEstimates
import Results.EPathForce
import Results.ERebuildMain
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)

open TraceRef

/-- Path II estimates away from zero at the same primal point for every admissible solution. -/
def FixedMetricII (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : PathData (body v z) φ₀ p₀) (δ : ℝ) : Prop :=
  ∃ M D B R : ℝ, 0 < B ∧ 0 < R ∧ (∀ x, |ricci φ₀ p₀ x| ≤ D) ∧
    ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
    t ∈ Ico δ 1 → Primal (body v z) f p → Normalized f φ₀ p₀ → Equation f φ₀ p p₀ t c →
    Reconstructed height hv T.target f p →
    Input.Control f φ₀ p p₀ c M D ∧ Gap.Trace.Estimate f φ₀ B R

include hz in
theorem fixed_metric_II [Nonempty ι] [DecidableEq ι]
    (hr : EntropyReference height hv T.target φ₀ p₀)
    (hgood : GoodCone.good v F.next) (ht : GlobalTrace v F z) :
    ∀ {δ : ℝ}, 0 < δ → δ < 1 → FixedMetricII height hv T δ := by
  intro δ hδ _
  obtain ⟨dh,dk,hd,b,hφ,hp⟩ := hr
  let V := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height T.target.compact
  have hw : V.g = Reference.g v F z := by
    change Weight.grad v F z (fun _ => 0) = _
    funext x
    simp [Weight.grad]
  have TT : PathData (body v z) φ₀ V.q := hp ▸ T
  have hin := path_inputs v F z hv hz hgood V hw TT.reference ht
  have hb : BothEstimates v F z φ₀ p₀ := by
    rw [hp]
    exact estimates v F z V TT hin
  obtain ⟨B,R,hB,hR,h⟩ := hb.2 δ hδ
  obtain ⟨_,D₀,hD,_⟩ := T.first
  obtain ⟨M,D,H⟩ := T.second δ hδ
  refine ⟨M,max D D₀,B,R,hB,hR,fun x => (hD x).trans (le_max_right _ _),?_⟩
  intro t c f p ht' A hn he hr'
  refine ⟨?_,?_⟩
  · obtain ⟨hc,hf⟩ := H t c f p ht' A he hn
    refine ⟨hc.trans (le_max_left _ _),?_⟩
    intro x
    obtain ⟨hu,hl,hr⟩ := hf x
    exact ⟨hu,(Real.exp_le_exp.mpr (by linarith [le_max_left D D₀])).trans hl,
      hr.trans (Real.exp_le_exp.mpr (by linarith [le_max_left D D₀]))⟩
  obtain ⟨u,k,du,dk',hd',_,hq⟩ := hr'
  let U := Weight.asBarrier v F z u k hv du dk' hd' height T.target.compact
  subst p
  exact h t c U f ht' ⟨k,dk',rfl⟩ A he hn

theorem pentagon_fixed_metric_II (hz : z ∈ interior PentagonGeometry.fan.body)
    (D : PathData (body PentagonToric.ray z) φ₀ p₀)
    (hr : EntropyReference PentagonToric.height_one GoodCone.Pentagon.dual_eq D.target φ₀ p₀)
    {δ : ℝ} (hδ : 0 < δ) (hl : δ < 1) :
    FixedMetricII PentagonToric.height_one GoodCone.Pentagon.dual_eq D δ := by
  refine fixed_metric_II _ _ hz D hr ?_ (global_pentagon z hz) hδ hl
  rw [show PentagonGeometry.fan.next = PentagonToric.nextIndex by funext i; fin_cases i <;> rfl]
  exact GoodCone.Pentagon.all_faces

theorem hexagon_fixed_metric_II (hz : z ∈ interior HexagonFan.fan.body)
    (D : PathData (body HexagonToric.ray z) φ₀ p₀)
    (hr : EntropyReference HexagonToric.height_one GoodCone.Hexagon.dual_eq D.target φ₀ p₀)
    {δ : ℝ} (hδ : 0 < δ) (hl : δ < 1) :
    FixedMetricII HexagonToric.height_one GoodCone.Hexagon.dual_eq D δ := by
  refine fixed_metric_II _ _ hz D hr ?_ (global_hexagon z hz) hδ hl
  rw [show HexagonFan.fan.next = HexagonToric.nextIndex by funext i; fin_cases i <;> rfl]
  exact GoodCone.Hexagon.all_faces

#print axioms fixed_metric_II
#print axioms pentagon_fixed_metric_II
#print axioms hexagon_fixed_metric_II
end PolarVolumes.LocalLift
