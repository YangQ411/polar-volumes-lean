import Results.OpenDual
noncomputable section
namespace PolarVolumes.OpenPath
open Lifted
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 12000
set_option synthInstance.maxHeartbeats 200000
abbrev DualField {K : Type} [TopologicalSpace K] (w : K → K → ℝ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Lifted.Field w (V →L[ℝ] ℝ)
def addBoth (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Y × Y →L[ℝ] Y :=
  ContinuousLinearMap.fst ℝ Y Y + ContinuousLinearMap.snd ℝ Y Y

variable {E Q ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Cover ι E Q) (α : ℝ)

def gradientMap : A.TwoSpace α →L[ℝ] Field (A.weight α) (Grad E) :=
  (ContinuousLinearMap.fst ℝ (Field (A.weight α) (Grad E)) (Field (A.weight α) (Hess E))).comp
    ((ContinuousLinearMap.snd ℝ (A.ZeroSpace α) _).comp
      (jets (A.weight α) A.point A.U A.coord).subtypeL)

/-- First and second jet contractions on the full large Hölder space of a fixed cover. -/
theorem chart_operator (a : DualField (A.weight α) (Grad E))
    (b : DualField (A.weight α) (Hess E)) :
    ∃ L : A.TwoSpace α →L[ℝ] X0 (A.weight α) id,
      ∀ k x, val (L k) x = a.val.1 x (k.val.2.1.val.1 x) + b.val.1 x (k.val.2.2.val.1 x) := by
  obtain ⟨P,hP⟩ := dual_field (V:=Grad E) (w:=A.weight α) a
  obtain ⟨R,hR⟩ := dual_field (V:=Hess E) (w:=A.weight α) b
  let J := gradientMap A α
  let D := hessianMap A α
  refine ⟨(addBoth (X0 (A.weight α) id)).comp ((P.comp J).prod (R.comp D)),?_⟩
  intro k x
  exact congrArg₂ (· + ·) (hP (J k) x) (hR (D k) x)

theorem cover_operator (a : DualField (A.weight α) (Grad E))
    (b : DualField (A.weight α) (Hess E))
    (ho : ∀ (k : A.TwoSpace α) x y, A.point x = A.point y →
      a.val.1 x (k.val.2.1.val.1 x) + b.val.1 x (k.val.2.2.val.1 x) =
      a.val.1 y (k.val.2.1.val.1 y) + b.val.1 y (k.val.2.2.val.1 y)) :
    ∃ L : A.TwoSpace α →L[ℝ] A.ZeroSpace α,
      ∀ k x, val (L k) x = a.val.1 x (k.val.2.1.val.1 x) + b.val.1 x (k.val.2.2.val.1 x) := by
  obtain ⟨P,hP⟩ := chart_operator A α a b
  let M := (compatible (A.weight α) id).subtypeL.comp P
  have hm (k : A.TwoSpace α) : M k ∈ compatible (A.weight α) A.point := by
    intro x y h
    change val (P k) x = val (P k) y
    rw [hP,hP,ho k x y h]
  exact ⟨M.codRestrict _ hm,hP⟩
#print axioms cover_operator
end PolarVolumes.OpenPath