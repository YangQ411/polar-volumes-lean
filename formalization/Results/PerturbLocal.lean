import Results.PerturbCut
import Results.PerturbSolve
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set Metric
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
variable {α : ℝ}

def LocalBound {V : Type} [NormedAddCommGroup V] (g : E → V) (α M : ℝ) :=
  (∀ x, ‖x‖ < 1/4 → ‖g x‖ ≤ M) ∧
  ∀ x y, ‖x‖ < 1/4 → ‖y‖ < 1/4 → ‖g x - g y‖ ≤ M * dist x y ^ α

def LocalCoeff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : E → V →L[ℝ] ℝ) (α M : ℝ) := LocalBound A α M

lemma tapered_small {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : E → V →L[ℝ] ℝ} {ε : ℝ} (he : 0 < ε) (hα : 0 < α) (hl : α < 1)
    (ha : LocalBound A α (ε/9)) : Small (fun x => taper x • A x) α ε := by
  obtain ⟨b,c⟩ := taper_bound A hα hl (by positivity : 0 ≤ ε/9) ha.1 ha.2
  refine ⟨fun x => (b x).trans (by linarith),?_,?_⟩
  · intro x y
    exact (c x y).trans_eq (by ring)
  intro x hx
  simp only [taper_zero hx.le,zero_smul]

theorem local_particular (hα : 0 < α) (hl : α < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (A : Coeff) (f : E → ℝ) {M : ℝ},
      LocalCoeff (V:=FullJet) A α δ → 0 ≤ M → LocalBound f α M →
      ∃ u : E → ℝ, Jet univ α (M*C) u ∧ ∀ x ∈ ball (0:E) (1/8),
        lap u x + A x (entries u x) = f x := by
  obtain ⟨ε,C,he,hc,H⟩ := particular hα hl
  refine ⟨ε/9,9*C,by positivity,by positivity,?_⟩
  intro A f M ha hm hf
  let g := fun x => taper x • f x
  obtain ⟨b,c⟩ := taper_bound f hα hl hm hf.1 hf.2
  have bg : Bound univ α (9*M) g :=
    ⟨fun x _ => (b x).trans (by linarith),fun x _ y _ => c x y⟩
  have supp : tsupport g ⊆ closedBall 0 (1/4) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    rw [mem_closedBall,dist_zero_right,not_le] at hn
    exact hx (by simp [g,taper_zero hn.le])
  obtain ⟨u,hu,eq⟩ := H _ g (tapered_small (V:=FullJet) he hα hl ha) (by positivity) bg supp
  rw [show M*(9*C) = 9*M*C by ring]
  refine ⟨u,hu,?_⟩
  intro x hx
  rw [mem_ball,dist_zero_right] at hx
  have h := eq x (by rw [mem_ball,dist_zero_right]; linarith)
  simpa only [g,taper_eq hx.le,one_smul] using h

#print axioms local_particular
end PolarVolumes.Schauder.Newton
