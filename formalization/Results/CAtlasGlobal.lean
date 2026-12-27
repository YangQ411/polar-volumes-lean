import Results.CAtlasLoad
import Results.CAtlasExtend
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 360000
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
  {A : Cover I Z4 Plane} {α : ℝ}
  (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
  {k : Plane → Plane} (dk : ∀ q ∈ body v z, ContDiffAt ℝ ∞ k q)
  (hd : ∀ q ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) q)
  (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)

include hv dk hd hU in
theorem Genuine.from_lifts [Finite I] (H : Genuine v z A) (hk : IsCompact (body v z))
    (ha : 0 < α) (hl : α < 1) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Model.L (body v z) ℝ) (g : A.ZeroSpace α) (d : ℝ),
      WeakChartLift U r d (H.load hk ha g) m →
      ∃ u : A.TwoSpace α,
        (jetValue u =ᵐ[volume.restrict (body v z)] ⇑m) ∧
        ‖u‖ ≤ C * (‖m‖ + ‖g‖ + |d|) ∧
        ∀ i, ContDiffOn ℝ 2 (jetValue u ∘ A.proj i) (A.U i) := by
  let P := {p : Model.L (body v z) ℝ × A.ZeroSpace α × ℝ //
    WeakChartLift U r p.2.2 (H.load hk ha p.2.1) p.1}
  let mass (p : P) := p.val.1
  let R (p : P) := ‖p.val.1‖ + ‖p.val.2.1‖ + |p.val.2.2|
  have hr (p : P) : 0 ≤ R p := by unfold R; positivity
  have hlocal (i : I) (w : Z4) (hw : w ∈ closure (A.U i)) :
      ∃ W : Set Z4, IsOpen W ∧ w ∈ W ∧ ∃ C : ℝ, ∀ p : P,
        ∃ f : Z4 → ℝ, Schauder.Jet W α (C * R p) f ∧
          f =ᵐ[volume.restrict W] ⇑(mass p) ∘ A.proj i := by
    obtain ⟨s,_,a,hu,hp⟩ := H.1 i
    rw [hu] at hw
    rw [hp]
    obtain ⟨W,ho,hx,C,h⟩ := H.extend_chart hv dk hd U hU ha hl r a (a.valid hw)
    exact ⟨W,ho,hx,C,fun p => h _ _ _ _ (H.load_eq hk ha p.val.2.1) p.property⟩
  obtain ⟨C,hC,he⟩ := H.finite_upgrade ha hl mass R hr hlocal
  exact ⟨C,hC,fun m g d hw => he ⟨(m,g,d),hw⟩⟩

#print axioms Genuine.from_lifts
end PolarVolumes.LocalLift
