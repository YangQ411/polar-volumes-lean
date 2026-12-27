import Results.FLimitAmbient
import Results.FLimitTransport
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : PathData (body v z) φ₀ p₀)
    (H : Genuine v z A)


include H in
theorem inverse_transport_global {U V : Barrier (body v z)}
    (T' : Target (body v z))
    {Y : Plane → Plane} (hY : ContDiff ℝ ∞ Y)
    (h : ∀ x, Y (U.q x) = V.q x)
    (m : ℝ) (hm : 0 < m) (hr : ∀ x, m ≤ jacobian V.q x / jacobian U.q x) :
    ∃ Z : Plane → Plane, ContDiff ℝ ∞ Z ∧ ∀ x, Z (V.q x) = U.q x := by
  obtain ⟨Z,hZ,_,he⟩ := transport_inverse T' U V hY h m hm hr
  obtain ⟨a,ha,he'⟩ := ambient_transport H (f:=Z)
    (fun q hq => ⟨Z,hZ _ hq,Eventually.of_forall fun _ _ => rfl⟩)
  exact ⟨a,ha,fun x => (he' (interior_subset (V.mem x))).trans (he x)⟩

theorem first_ricci_difference {K : Set Plane}
    {f f₀ : Plane → ℝ} {p p' : Plane → Plane} {t c : ℝ}
    (P : Primal K f p) (B : Primal K f₀ p') (hf : First f₀ p p' t c) (x : Plane) :
    (ricci f₀ p' x - ricci f p x - (t * ricci f₀ p' x + c)) / 3 = f x - f₀ x := by
  rw [← hf x,ricci,ricci,
    Real.log_div (by positivity) (B.det_pos _).ne',
    Real.log_div (by positivity) (P.det_pos _).ne',
    Real.log_div (P.det_pos _).ne' (B.det_pos _).ne',
    Real.log_mul (show (9:ℝ) ≠ 0 by norm_num) (Real.exp_pos _).ne',
    Real.log_mul (show (9:ℝ) ≠ 0 by norm_num) (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp]
  ring

include T in
theorem first_reverse_margin {f : Plane → ℝ} {p : Plane → Plane} {t c : ℝ}
    (P : Primal (body v z) f p) (hf : First φ₀ p p₀ t c) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ jacobian p₀ x / jacobian p x := by
  obtain ⟨m,hm,hx⟩ := ratio_margin T (-t) (-c)
  refine ⟨m,hm,fun x => ?_⟩
  have h := hx x
  rw [neg_mul,← neg_add,← hf x, Real.exp_neg,
    Real.exp_log (div_pos (P.det_pos _) (T.reference.det_pos _)), inv_div] at h
  exact h

#print axioms inverse_transport_global
#print axioms first_ricci_difference
#print axioms first_reverse_margin
end PolarVolumes.LocalLift
