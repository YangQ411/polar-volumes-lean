import Results.ESpatialInstances
import Results.ESpatialBranch
import Results.ESpatialDilatation
import Results.ESpatialTaper
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {β : ℝ}

def Witness (A : V × FullJet → ℝ) (D : V × FullJet → FullJet)
    (b p : SectionSpace β V) (z : SectionSpace β FullJet) : Prop :=
  ∃ w : E → ℝ, ContDiff ℝ 2 w ∧ tsupport w ⊆ closedBall 0 (1/8) ∧
    ∀ x, entries w x = readAt z x + D (readAt b x + readAt p x,readAt z x) ∧
      lap w x = A (readAt b x + readAt p x,readAt z x)

theorem frozen_branch (hb : 0 < β) (hl : β < 1) (b : SectionSpace β V)
    {A : V × FullJet → ℝ} {D : V × FullJet → FullJet}
    (hA : ContDiff ℝ ∞ A) (hD : ContDiff ℝ ∞ D)
    (ha : ∀ x, A (readAt b x,0) = 0)
    (hd : ∀ x, D (readAt b x,0) = 0)
    (da : ∀ x, HasFDerivAt (fun z => A (readAt b x,z)) (0 : FullJet →L[ℝ] ℝ) 0)
    (dd : ∀ x, HasFDerivAt (fun z => D (readAt b x,z)) (0 : FullJet →L[ℝ] FullJet) 0) :
    ∃ U : SectionSpace β V → SectionSpace β FullJet, U 0 = 0 ∧
      (∀ᶠ p in 𝓝 (0:SectionSpace β V), ContDiffAt ℝ ∞ U p) ∧
      ∀ᶠ t in 𝓝 (0:SectionSpace β V × SectionSpace β FullJet),
        Witness A D b t.1 t.2 → t.2 = U t.1 := by
  obtain ⟨J,hJ⟩ := cutoff_response hb hl
  obtain ⟨F,hF,eF,dF,vF⟩ := dilated_lift b hA ha da
  obtain ⟨G,hG,eG,dG,vG⟩ := dilated_lift b hD hd dd
  obtain ⟨U,hU,hs,ht⟩ := small_branch J F G hF hG eF eG dF dG
  refine ⟨U,hU,hs,?_⟩
  filter_upwards [ht] with t hu hw
  obtain ⟨w,c,k,v⟩ := hw
  have eq : data (F t) = lap w := by
    funext x
    exact (vF t x).trans (v x).2.symm
  apply hu
  apply sections_ext
  intro x
  change readAt t.2 x + readAt (G t) x = _
  rw [vG,← (v x).1,hJ,solve,eq]
  exact (localized_entries c k x).symm

#print axioms frozen_branch
end PolarVolumes.Spatial
