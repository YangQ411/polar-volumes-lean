import Results.EExpoInverse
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

theorem inverse_frame {χ g : Z → Z} {x : Z} (h : Regular χ x)
    (hl : ∀ᶠ y in 𝓝 x, g (χ y) = y) : InverseJet χ x g := by
  obtain ⟨γ,hγ⟩ := inverse_exists h
  obtain ⟨e,he⟩ := h.2
  have hd : HasFDerivAt χ (e : Z →L[ℝ] Z) x := by
    rw [he]; exact (h.1.differentiableAt (by simp)).hasFDerivAt
  have hh := h.1.hasStrictFDerivAt hd (by simp)
  have eq : g =ᶠ[𝓝 (χ x)] γ :=
    EventuallyEq.trans (hh.localInverse_unique hl) (EventuallyEq.symm (hh.localInverse_unique hγ.left))
  exact ⟨hγ.smooth.congr_of_eventuallyEq eq,hl,
    (eq.and hγ.right).mono (fun _ ht => (congrArg χ ht.1).trans ht.2),
    eq.fderiv_eq.trans hγ.first,fun u v => by rw [(eq.fderiv (𝕜:=ℝ)).fderiv_eq,hγ.second]⟩

theorem open_frame {χ : Z → Z} {x : Z} {U : Set Z} (hU : IsOpen U) (hx : x ∈ U)
    (hr : ∀ y ∈ U, Regular χ y) :
    ∃ (V : Set Z) (g : Z → Z), IsOpen V ∧ χ x ∈ V ∧ InverseJet χ x g ∧
      ∀ z ∈ V, g z ∈ U ∧ χ (g z) = z ∧ InverseJet χ (g z) g := by
  obtain ⟨g,hg⟩ := inverse_exists (hr x hx)
  have ht : Tendsto g (𝓝 (χ x)) (𝓝 x) := by
    have h := hg.smooth.continuousAt.tendsto
    rw [hg.left.self_of_nhds] at h
    exact h
  have hm : ∀ᶠ z in 𝓝 (χ x), g z ∈ U ∧ χ (g z) = z ∧ InverseJet χ (g z) g := by
    filter_upwards [hg.right,ht.eventually (hU.eventually_mem hx),
      ht.eventually (eventually_eventually_nhds.mpr hg.left)] with z hz hu hl
    exact ⟨hu,hz,inverse_frame (hr _ hu) hl⟩
  obtain ⟨V,hV,h₁,h₂⟩ := mem_nhds_iff.mp hm
  exact ⟨V,g,h₁,h₂,hg,fun _ hz => hV hz⟩

#print axioms open_frame
end Expo
end PolarVolumes.LocalLift
