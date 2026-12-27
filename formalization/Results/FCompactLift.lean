import Results.FCompactFixed
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000


namespace Expo
open Transverse.Label OpenPath
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane}
    {s : Set Plane} (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
    (hk : IsCompact (body v z))

open PathCompact Schauder


variable {w : ℕ → Plane → ℝ} {W : Plane → ℝ} {a : LiftDomain v z s} {x : Z4} {b : ℝ}

theorem LiftBound.pull_limit (h : LiftBound a F b w x) (l : Ultrafilter ℕ) :
    let W := fun q => limUnder (l : Filter ℕ) (fun n => w n q)
    ContinuousAt (pull a W) x ∧
    Tendsto (fun n => pull a (w n) x) (l : Filter ℕ) (𝓝 (pull a W x)) := by
  intro W
  obtain ⟨hχ,V,g,hV,hx,hg,hφ,hd⟩ := h
  let d := fun n => (refPot a F b + pull a (w n)) ∘ g
  let φ := refPot a F b ∘ g
  let D := fun y => limUnder (l : Filter ℕ) (fun n => d n y)
  have hc := compact_limit (f:=d) l hd
  have ht (y) (hy : y ∈ V) : Tendsto (fun n => pull a (w n) (g y)) (l : Filter ℕ)
      (𝓝 ((D - φ) y)) := by
    have ht' : Tendsto (fun n => d n y) (l : Filter ℕ) (𝓝 (D y)) :=
      (continuous_fst.tendsto (chartEntries D y)).comp (hc y hy).2.1
    simpa only [d,φ,Pi.sub_apply,Function.comp_apply,Pi.add_apply,add_sub_cancel_left]
      using ht'.sub (tendsto_const_nhds (x:=φ y))
  have he : EqOn (pull a W ∘ g) (D - φ) V := fun _ hy => (ht _ hy).limUnder_eq
  have hcg : ContinuousAt (pull a W ∘ g) (coordinate a F x) :=
    ((hc _ hx).1.continuousAt.sub (hφ _ hx).2).congr
      (he.eventuallyEq_of_mem (hV.mem_nhds hx)).symm
  constructor
  · apply (hcg.comp hχ).congr
    filter_upwards [hg.left] with z hz
    change pull a W (g (coordinate a F z)) = pull a W z
    rw [hz]
  have ht' := ht _ hx
  rw [← he hx,Function.comp_apply,hg.left.self_of_nhds] at ht'
  exact ht'

theorem LiftBound.pull_jets (h : LiftBound a F b w x) {σ : ℕ → ℕ}
    (ht : ∀ q ∈ body v z, Tendsto (fun n => w (σ n) q) atTop (𝓝 (W q))) :
    ∃ g, InverseJet (coordinate a F) x g ∧ ∀ᶠ y in 𝓝 (coordinate a F x),
      Tendsto (fun n => chartEntries ((refPot a F b + pull a (w (σ n))) ∘ g) y) atTop
        (𝓝 (chartEntries ((refPot a F b + pull a W) ∘ g) y)) := by
  obtain ⟨_,V,g,hV,hx,hg,hφ,hd⟩ := h
  let d := fun n => (refPot a F b + pull a (w (σ n))) ∘ g
  refine ⟨g,hg,eventually_of_mem (hV.mem_nhds hx) (jets_of_values (f:=d) hV ?_ ?_)⟩
  · intro y hy
    obtain ⟨s,hs,B,hB,hb⟩ := hd y hy
    exact ⟨s,hs,B,hB,fun n => hb (σ n)⟩
  intro y hy
  exact (tendsto_const_nhds (x:=refPot a F b (g y))).add (ht _ (hφ y hy).1)

#print axioms LiftBound.pull_limit
#print axioms LiftBound.pull_jets
end Expo
end PolarVolumes.LocalLift