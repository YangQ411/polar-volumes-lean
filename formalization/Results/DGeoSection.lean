import Results.DGeoSpec
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 17000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}

namespace RadialJet

/-- Match a chart function to the value given by a possibly different section.
On the open overlap, comparison is first made over the interior, which has
full lifted measure. Its continuous extension is unique, even at a vertex. -/
theorem to_section {s t K : Set Plane} {T T' : Plane ≃ₗ[ℝ] Plane} {q₀ q₁ : Plane}
    (hcv : Convex ℝ K) (hs : IsOpen s) (ht : IsOpen t)
    (hK : s ∩ sector T q₀ = s ∩ K) (hL : t ∩ sector T' q₁ = t ∩ K)
    {f : Plane → ℝ} {u v : Z → ℝ} (hc : ContinuousOn u (domain T q₀ s))
    (hd : ContinuousOn v (domain T' q₁ t))
    (he : ∀ z ∈ domain T q₀ s, liftPoint T q₀ z ∈ interior K → u z = f (liftPoint T q₀ z))
    (hj : ∀ z ∈ domain T' q₁ t, liftPoint T' q₁ z ∈ interior K → v z = f (liftPoint T' q₁ z))
    {w : Z} (hw : w ∈ domain T q₀ s) (htw : liftPoint T q₀ w ∈ t) :
    u w = v (sectionRoot T' q₁ (liftPoint T q₀ w)) := by
  have hi : (s ∩ t) ∩ sector T q₀ ⊆ K := by
    intro q hq
    exact (show q ∈ s ∩ K from by rw [← hK]; exact ⟨hq.1.1,hq.2⟩).2
  have hp (x) (hx : x ∈ domain T q₀ (s ∩ t)) :
      liftPoint T q₀ x ∈ sector T' q₁ :=
    (show liftPoint T q₀ x ∈ t ∩ sector T' q₁ from by
      rw [hL]; exact ⟨hx.2,hi ⟨hx,in_sector _ _ x⟩⟩).2
  let g := sectionRoot T' q₁ ∘ liftPoint T q₀
  have hg (x) (hx : x ∈ domain T q₀ (s ∩ t)) :
      liftPoint T' q₁ (g x) = liftPoint T q₀ x := lift_sectionRoot (hp x hx)
  have hm : MapsTo g (domain T q₀ (s ∩ t)) (domain T' q₁ t) := by
    intro x hx
    change liftPoint T' q₁ (g x) ∈ t
    rw [hg x hx]
    exact hx.2
  have hu : domain T q₀ (s ∩ t) ⊆ domain T q₀ s := fun _ hx => hx.1
  have ho := domain_open T q₀ (hs.inter ht)
  have hq : EqOn u (v ∘ g) (domain T q₀ (s ∩ t)) := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) ?_ ho (hc.mono hu)
      (hd.comp (sectionRoot_cont.comp (lift_smooth T q₀).continuous).continuousOn hm)
    filter_upwards [pull_ae T q₀ (hs.inter ht) hi (Oscillation.ae_inside hcv),
      ae_restrict_mem ho.measurableSet] with x hy hx
    have hh : liftPoint T' q₁ (g x) ∈ interior K := hg x hx ▸ hy
    exact (he x (hu hx) hy).trans ((hj (g x) (hm hx) hh).trans (congrArg f (hg x hx))).symm
  exact hq (show w ∈ domain T q₀ (s ∩ t) from ⟨hw,htw⟩)

#print axioms to_section
end RadialJet
end PolarVolumes.LocalLift
