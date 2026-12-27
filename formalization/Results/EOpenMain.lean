import Results.EBranchStatement
import Results.EEllipticMain
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane} {α : ℝ}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)

open Continuation FluxJet

include H ha hl hz in
/-- Local continuation in the original labelled class. No endpoint or other
later solution is manufactured. Every path hypothesis refers to the base. -/
theorem smooth_admissible_open [Nonempty ι]
    (hr : EntropyReference height hv T.target φ₀ p₀)
    (j : Route) (b t c : ℝ) (ht : t ∈ allowed j) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    Normalized f φ₀ p₀ → onPath j f φ₀ U.q p₀ t c →
    OpenAt height hv T A α k f U.q j t c := by
  intro U f hn he
  obtain ⟨L,Q,n,a,B,C,hI⟩ :=
    inverse_data height hv hz T h k dh dk hd H ha hl j b t c
      (EntropyReference.smooth height hv T hr) ht hn he
  obtain ⟨g,hs,hg⟩ := forcing height hv T h k dh dk hd H ha hl hr j b t c ht he
  refine ⟨L,Q,n,a,g,B,C,hI,hs,hg,?_⟩
  intro D
  obtain ⟨_,hL,hQ,hm,h1,hB,_⟩ := hI
  have hp := nearby_primal hv T k dk hd H ha U rfl j b t c he L Q hQ n
    (A.inclusion α a) g h1 hg
  rw [ratio_eq] at hp
  obtain ⟨u,hu⟩ := branch_data j t L Q n a g B hB
  refine ⟨hp,u,hu,?_⟩
  obtain ⟨_,_,_,hu0,huC,_,hsol,_⟩ := hu
  have hsp := spatial_regular hv k dk hd H ha hl U rfl L Q hL hQ n (A.inclusion α a) g
    h1 hs (Continuation.slope j*t) (Continuation.slope j)
  have hu' : Tendsto (fun ε => (u ε).1) (𝓝 0) (𝓝 (0:A.TwoSpace α)) := by
    have ht' := huC.fst.tendsto
    rw [hu0] at ht'
    exact ht'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds hsol,
    mem_nhdsWithin_of_mem_nhds (hu'.eventually hp),
    mem_nhdsWithin_of_mem_nhds (hu'.eventually hsp)] with ε ht' hε hpr hreg
  have hzero : D (ε,u ε) = 0 := hε.2.1
  have hx := hreg ε (u ε).2 hzero
  obtain ⟨hw,hrec⟩ := reconstruct_jet height hv T h k dh dk hd H ha b (u ε).1 L Q hQ
    hpr.1 hx hpr.2.1
  have hi := mean_preserved T H ha (U.primal.shift b) hn (u ε).1
    ((hm _).symm.trans hε.2.2)
  exact ⟨ht',hε.1,hzero,hε.2.2,hpr.1,hx,hw,hpr.2.1,hi,
    (hpr.2.2 ε (u ε).2).mp (congrArg Prod.fst hzero),hrec⟩

#print axioms smooth_admissible_open
end PolarVolumes.LocalLift
