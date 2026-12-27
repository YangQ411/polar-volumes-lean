import Results.DInverseStage
import Results.DEnergyStartPolygons
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane} {α : ℝ}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)

variable {f pφ : Plane → ℝ} {p : Plane → Plane} {t c : ℝ}

theorem InverseStage.first (ht : t ∈ Icc (0:ℝ) 1) (he : First φ₀ p p₀ t c) :
    InverseStage f φ₀ p p₀ 0 := Or.inl ⟨rfl,t,ht,c,he⟩

include T in
theorem InverseStage.start : InverseStage φ₀ φ₀ p₀ p₀ 0 :=
  InverseStage.first (by constructor <;> norm_num : (0:ℝ) ∈ Icc 0 1) T.start.1

include T in
theorem InverseStage.junction (pr : Primal (body v z) f p) (he : First φ₀ p p₀ 1 c) :
    c = 0 ∧ Equation f φ₀ p p₀ 0 0 ∧ InverseStage f φ₀ p p₀ 0 :=
  ⟨(T.join c f p pr he).1,(T.join c f p pr he).2,
    InverseStage.first (by constructor <;> norm_num) he⟩

include T in
theorem InverseStage.second_zero (pr : Primal (body v z) f p)
    (he : Equation f φ₀ p p₀ 0 c) :
    c = 0 ∧ First φ₀ p p₀ 1 c ∧ InverseStage f φ₀ p p₀ 0 := by
  have hh : First φ₀ p p₀ 1 c := by
    intro x
    simpa [ricci] using he x
  have a := InverseStage.junction T pr hh
  exact ⟨a.1,hh,a.2.2⟩

theorem InverseStage.second (V : Barrier (body v z))
    (P : Primal (body v z) φ₀ V.q)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : Equation f φ₀ p V.q t c) :
    InverseStage f φ₀ p V.q (3*t) :=
  Or.inr ⟨TraceRef.smooth_primal V P,t,ht,rfl,c,he⟩

#print axioms InverseStage.second_zero
#print axioms InverseStage.second
end PolarVolumes.LocalLift
