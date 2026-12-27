import Extremal.TraceChange
noncomputable section
namespace Extremal
open Geo Geo.Transport Geo.Forward P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Fwd.Warp
open MeasureTheory Set TopologicalSpace Filter P3A
open PolarVolumes.Reduction.Patch (Coord)
open scoped ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 3000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)


def Zfield (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)
    (u : E 3) (i : J) (x : Domain) : Domain :=
  (negJ h d i u (1,x)).2

theorem Zsmooth (u : E 3) (i : J) : ContDiff ℝ ∞ (Zfield h d u i) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have ht := negJ_smooth h d (i:=i) (within (toTarget h i x)) u
  have hx : ContDiffAt ℝ ∞ (fun z : Domain => ((1:ℝ),z)) x := contDiffAt_const.prodMk contDiffAt_id
  exact (ht.comp x hx).snd

theorem Zchange (u : E 3) :
    ∀ i j x, (Vol.chart D i).symm x ∈ (D j).source →
      fderiv ℝ ((Vol.chart D j) ∘ (Vol.chart D i).symm) x (Zfield h d u i x) =
        Zfield h d u j ((Vol.chart D j) ((Vol.chart D i).symm x)) := by
  intro i j x hy
  let p : R := (1,x)
  let F := (Vol.chart D j) ∘ (Vol.chart D i).symm
  have hp : p ∈ (A D i).target := ⟨show (0:ℝ)<1 from one_pos,toTarget h i x⟩
  have ht : (A D i).symm p ∈ (A D j).source := ⟨trivial,by rwa [Vol.source]⟩
  have hs : inChart D a i j 0 = F := by
    funext z
    change Vol.chart D j (a 0 ((Vol.chart D i).symm z)) = _
    rw [h.torus.2.2.1]
    rfl
  have hx : a 0 ((Vol.chart D i).symm x) ∈ (D j).source := by rwa [h.torus.2.2.1]
  have df : DifferentiableAt ℝ F x := hs ▸ (actSmooth i h.torus j 0 hx).differentiableAt (by simp)
  have ds : HasFDerivAt (shift D a i j 0)
      ((ContinuousLinearMap.fst ℝ ℝ Domain).prod
        ((fderiv ℝ F x).comp (ContinuousLinearMap.snd ℝ ℝ Domain))) p := by
    unfold shift
    rw [hs]
    exact (hasFDerivAt_fst (𝕜:=ℝ) (p:=p)).prodMk
      (df.hasFDerivAt.comp p (f:=Prod.snd) (hasFDerivAt_snd (𝕜:=ℝ) (p:=p)))
  have eq := change_negJ h d hp ht u
  rw [ds.fderiv] at eq
  unfold shift at eq
  rw [hs] at eq
  exact congrArg Prod.snd eq

end Extremal
#print axioms Extremal.Zchange
#print axioms Extremal.Zsmooth
