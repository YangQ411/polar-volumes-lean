import Results.OpenRatio
import Results.OpenFrame
noncomputable section
namespace PolarVolumes.OpenPath
open Lifted Filter
open scoped Topology
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 120000

theorem restrict_strict {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : Submodule ℝ Y)
    (g : X → Y) (T : X →L[ℝ] Y) (h : HasStrictFDerivAt g T 0)
    (ht : ∀ k, T k ∈ S) (hg : ∀ᶠ k in 𝓝 (0:X), g k ∈ S) :
    ∃ (f : X → S) (D : X →L[ℝ] S), HasStrictFDerivAt f D 0 ∧
      (∀ k, (D k).val = T k) ∧ ∀ᶠ k in 𝓝 (0:X), (f k).val = g k := by
  classical
  let f : X → S := fun k => if h : g k ∈ S then ⟨g k,h⟩ else 0
  have hf : ∀ᶠ k in 𝓝 (0:X), (f k).val = g k := by
    filter_upwards [hg] with k hk
    simp [f,hk]
  refine ⟨f, T.codRestrict S ht,?_,fun _ => rfl,hf⟩
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at h ⊢
  intro c hc
  filter_upwards [h hc, (continuous_fst.tendsto ((0:X),(0:X))).eventually hf,
    (continuous_snd.tendsto ((0:X),(0:X))).eventually hf] with a ha h1 h2
  change ‖(f a.1).val - (f a.2).val - T (a.1 - a.2)‖ ≤ c * ‖a.1 - a.2‖
  rw [h1,h2]
  exact ha

theorem extend_strict {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (R : Submodule ℝ Y)
    (g : X → R) (T : X →L[ℝ] R) (h : HasStrictFDerivAt g T 0) :
    HasStrictFDerivAt (R.subtypeL ∘ g) (R.subtypeL.comp T) 0 :=
  R.subtypeL.hasStrictFDerivAt.comp (0:X) h

variable {K Q X : Type} [TopologicalSpace K] [DiscreteTopology K]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {w : K → K → ℝ}

theorem descend_strict (p : K → Q) (g : X → X0 w id) (T : X →L[ℝ] X0 w id)
    (h : HasStrictFDerivAt g T 0)
    (ht : ∀ k x y, p x = p y → val (T k) x = val (T k) y)
    (hg : ∀ᶠ k in 𝓝 (0:X), ∀ x y, p x = p y → val (g k) x = val (g k) y) :
    ∃ (f : X → X0 w p) (D : X →L[ℝ] X0 w p), HasStrictFDerivAt f D 0 ∧
      (∀ k x, val (D k) x = val (T k) x) ∧ ∀ᶠ k in 𝓝 (0:X), ∀ x, val (f k) x = val (g k) x := by
  let L := (compatible w id).subtypeL
  have h' : HasStrictFDerivAt (L ∘ g) (L.comp T) 0 := extend_strict (Y:=Field w ℝ) (compatible w id) g T h
  obtain ⟨f,D,hf,hd,he⟩ := restrict_strict (Y:=Field w ℝ) (compatible w p) (L ∘ g) (L.comp T) h' ht hg
  refine ⟨f,D,hf,fun k x => congrArg (fun u : Field w ℝ => u.val.1 x) (hd k),?_⟩
  filter_upwards [he] with k hk
  exact fun x => congrArg (fun u : Field w ℝ => u.val.1 x) hk

#print axioms descend_strict
end PolarVolumes.OpenPath