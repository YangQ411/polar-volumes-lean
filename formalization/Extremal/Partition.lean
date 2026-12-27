import Extremal.PartitionLaw
noncomputable section
namespace Extremal
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter Geo Geo.Forward
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 3500
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}


namespace Part
theorem sum (h : Link k D g ξ η a b ν) {Z : J → Domain → Domain} (law : CompatibleField D Z)
    (A : M → ℝ) (s : Finset M) (ρ : SmoothPartitionOfUnity s 𝓘(ℝ,Coord) M univ)
    (sub : ∀ j, tsupport (ρ j) ⊆ (D (h.idx j.val)).source) (q : M) :
    (∑ j : s, localTerm D Z A (h.idx j.val) (ϕ D (h.idx j.val) (ρ j)) q) = A q := by
  let i := h.idx q
  let x := Vol.chart D i q
  have e (y : M) : ∑ j : s, ρ j y = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ _)
  have he : (fun z => ∑ j : s, ϕ D i (ρ j) z) = (fun _ : Domain => (1 : ℝ)) :=
    funext fun z => e ((Vol.chart D i).symm z)
  have hd (j : s) : DifferentiableAt ℝ (ϕ D i (ρ j)) x :=
    (smooth h q (ρ j).contMDiff).differentiable (by simp) _
  have hz : (∑ j : s, fderiv ℝ (ϕ D i (ρ j)) x (Z i x)) = 0 := by
    have eq := congrArg (fun f : Domain → ℝ => fderiv ℝ f x (Z i x)) he
    rw [fderiv_fun_sum (fun j _ => hd j),ContinuousLinearMap.sum_apply] at eq
    simpa using eq
  calc
    _ = ∑ j : s, (ρ j q * A q + fderiv ℝ (ϕ D i (ρ j)) x (Z i x)) :=
      Finset.sum_congr rfl fun j _ => compare h law j.val q (ρ j).contMDiff (sub j) q (h.idx_mem q)
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,e,hz,one_mul,add_zero]
end Part

/-- Sum the compactly supported weak identities on a finite preferred
chart cover of the given link. -/
theorem partition (h : Link k D g ξ η a b ν) (Z : J → Domain → Domain)
    (hZ : ∀ i, Continuous (Z i)) (law : CompatibleField D Z)
    (A : M → ℝ) (ha : Continuous A)
    (zero : ∀ i (φ : Domain → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ y, localTerm D Z A i φ y ∂ν) = 0) :
    (∫ y, A y ∂ν) = 0 := by
  let _ := h.compact
  let _ := h.t2
  let _ : BorelSpace M := ⟨h.volume.borel_eq⟩
  let _ := h.laws.1.finite
  obtain ⟨s,ρ,sub⟩ := Part.finite h
  let f (j : s) := localTerm D Z A (h.idx j.val) (Part.ϕ D (h.idx j.val) (ρ j))
  have hi (j : s) : Integrable (f j) ν :=
    (Part.continuous_term h law hZ ha j.val (ρ j).contMDiff (sub j)).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have eq : A = fun y => ∑ j : s, f j y := funext fun y => (Part.sum h law A s ρ sub y).symm
  rw [eq,integral_finsetSum _ (fun j _ => hi j)]
  exact Finset.sum_eq_zero fun j _ =>
    zero (h.idx j.val) _ (Part.smooth h j.val (ρ j).contMDiff) (Part.compact h _ (sub j))
end Extremal

#check Extremal.partition
#print axioms Extremal.partition
