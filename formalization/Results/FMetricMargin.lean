import Results.FMetricInverse
import Results.FMetricBoundary
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000


namespace Expo
open OpenPath
variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {s : Set Plane} (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
    (hk : IsCompact (body v z)) (b : ℝ)



include height hv dh dk hd hk in
theorem margin_frame (a : LiftDomain v z s) (hs : IsOpen s)
    (x : Z) (hx : x ∈ domain a.T a.q₀ s) :
    let G := basic a F 0 0 b
    ∃ (V : Set Z) (g : Z → Z) (δ D : ℝ), IsOpen V ∧ coordinate a F x ∈ V ∧
      InverseJet (coordinate a F) x g ∧ 0 < δ ∧ 0 < D ∧
      ∀ ζ ∈ V, g ζ ∈ domain a.T a.q₀ s ∧ coordinate a F (g ζ) = ζ ∧
        InverseJet (coordinate a F) (g ζ) g ∧ δ ≤ (G (g ζ)).a ∧
        δ ≤ determinant (G (g ζ)) ∧ blockTrace (G (g ζ)) ≤ D := by
  intro G
  let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
  let χ := coordinate a F
  have hx' := a.valid (subset_closure hx)
  have hc := basic_smooth hv _ _ dh dk hd b a x hx' U rfl
  have hp : Good (G x) := (basic_closed hv _ _ dh dk hd height hk b a hs _ (subset_closure hx)).2
  let δ := min (G x).a (determinant (G x)) / 2
  have hδ : 0 < δ := half_pos (lt_min hp.1 hp.2)
  have hlo : δ < min (G x).a (determinant (G x)) := half_lt_self (lt_min hp.1 hp.2)
  let D := |blockTrace (G x)| + 1
  have hD : blockTrace (G x) < D := lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
  have he : ∀ᶠ y in 𝓝 x, y ∈ domain a.T a.q₀ s ∧ δ ≤ (G y).a ∧
      δ ≤ determinant (G y) ∧ blockTrace (G y) ≤ D := by
    filter_upwards [(domain_open a.T a.q₀ hs).eventually_mem hx,
      hc.1.continuousAt.eventually (Ioi_mem_nhds (lt_min_iff.mp hlo).1),
      hc.det.continuousAt.eventually (Ioi_mem_nhds (lt_min_iff.mp hlo).2),
      hc.trace.continuousAt.eventually (Iio_mem_nhds hD)] with y hy h₁ h₂ h₃
    exact ⟨hy,le_of_lt h₁,le_of_lt h₂,le_of_lt h₃⟩
  obtain ⟨W,hW,hopen,hxW⟩ := mem_nhds_iff.mp he
  have hr : ∀ y ∈ W, Regular χ y := fun y hy =>
    genuine hv dk hd U rfl a (a.valid (subset_closure (hW hy).1))
  obtain ⟨V,g,hV,hxV,hg,H⟩ := open_frame hopen hxW hr
  refine ⟨V,g,δ,D,hV,hxV,hg,hδ,by unfold D; positivity,?_⟩
  intro ζ hζ
  obtain ⟨hw,hχ,hg'⟩ := H ζ hζ
  exact ⟨(hW hw).1,hχ,hg',(hW hw).2⟩

#print axioms margin_frame
end Expo
end PolarVolumes.LocalLift
