import Tube
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! P4. Apply the Banach-space inverse theorem in boundaryless real charts.
Only the smoothness germ and the one transverse derivative are required.
The domain of the inverse is constructed here. -/
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff

namespace P4
variable {M N E F A B : Type*}
  [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace A] [TopologicalSpace B]
  [ChartedSpace A M] [ChartedSpace B N]
  {I : ModelWithCorners ℝ E A} {J : ModelWithCorners ℝ F B}
  [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N]

def coord (I : ModelWithCorners ℝ E A) [I.Boundaryless] [IsManifold I ∞ M] (x : M) :
    PartialDiffeomorph I 𝓘(ℝ,E) M E ∞ where
  toPartialEquiv := extChartAt I x
  open_source := isOpen_extChartAt_source _
  open_target := isOpen_extChartAt_target _
  contMDiffOn_toFun := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  contMDiffOn_invFun := contMDiffOn_extChartAt_symm _

theorem transverse [CompleteSpace E] {f : M → N} {U : Set M} {x : M}
    (hf : ContMDiffOn I J ∞ f U) (hU : IsOpen U) (hx : x ∈ U)
    (L : TangentSpace I x ≃L[ℝ] TangentSpace J (f x))
    (hL : (L : TangentSpace I x →L[ℝ] TangentSpace J (f x)) = mfderiv I J f x) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  let c := extChartAt I x
  let d := extChartAt J (f x)
  let S := c.target ∩ c.symm ⁻¹' (U ∩ f ⁻¹' d.source)
  have hS : IsOpen S :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      (hf.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source (f x)))
  have hcx : x ∈ c.source := mem_extChartAt_source x
  have hdy : f x ∈ d.source := mem_extChartAt_source (f x)
  have hmem : c x ∈ S := by
    refine ⟨c.map_source hcx, ?_⟩
    rw [mem_preimage, c.left_inv hcx]
    exact ⟨hx,hdy⟩
  have hs : ContDiffOn ℝ ∞ (writtenInExtChartAt I J x f) S :=
    (contMDiffOn_iff.mp hf).2 x (f x)
  have hdf := (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hder : (L : TangentSpace I x →L[ℝ] TangentSpace J (f x)) =
      fderiv ℝ (writtenInExtChartAt I J x f) (c x) := by
    rw [hL, hdf.mfderiv_abuse, I.range_eq_univ, fderivWithin_univ]
  obtain ⟨e, he, hec, heS, his⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hs hS hmem (by simp) hder
  have hsm : ContDiffOn ℝ ∞ e e.source := by
    rw [he]
    exact hs.mono heS
  let a : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) E F ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := hsm.contMDiffOn
    contMDiffOn_invFun := his.contMDiffOn }
  have heq (z : M) (hz : z ∈ c.source) : e (c z) = d (f z) := by
    rw [he]
    change d (f (c.symm (c z))) = d (f z)
    rw [c.left_inv hz]
  refine ⟨((coord I x).trans a).trans (coord J (f x)).symm,
    ⟨⟨hcx,hec⟩, ?_⟩, ?_⟩
  · change e (c x) ∈ d.target
    rw [heq _ hcx]
    exact d.map_source hdy
  · rintro z ⟨⟨hz,hz'⟩,_⟩
    change f z = d.symm (e (c z))
    have hv : c.symm (c z) ∈ U ∩ f ⁻¹' d.source := (heS hz').2
    rw [c.left_inv hz] at hv
    rw [heq z hz, d.left_inv hv.2]
end P4
#check TauCeti.ContDiffOn.exists_openPartialHomeomorph
#print axioms TauCeti.ContDiffOn.exists_openPartialHomeomorph
#check P4.coord
#print axioms P4.coord
#check P4.transverse
#print axioms P4.transverse

namespace P4

variable {S V X E F A B : Type*}
  [TopologicalSpace S] [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace A] [TopologicalSpace B]
  [ChartedSpace A S] [ChartedSpace B X]
  {I : ModelWithCorners ℝ E A} {J : ModelWithCorners ℝ F B}
  {G H : Type*} [Group G] [Group S] [Group H]
  [MulAction G X] (split : G ≃* S × H) (σ : V → X)

/-- The derivative criterion for the entire orbit, before or after straightening. -/
theorem tube_of_derivative [CompactSpace S] [T2Space X]
    [TopologicalSpace.PseudoMetrizableSpace S] [TopologicalSpace.PseudoMetrizableSpace X]
    [ContMDiffMul I ∞ S] [I.Boundaryless] [J.Boundaryless] [IsManifold J ∞ X]
    [CompleteSpace E] [CompleteSpace V] {w : V} {R : ℝ} (hR : 0 < R)
    (rot : H → V → V) (hrot : ∀ h v, dist (rot h v) w = dist v w)
    (heq : ∀ h v, v ∈ Metric.ball w R → σ (rot h v) = split.symm (1,h) • σ v)
    (hstab : ∀ g : G, g • σ w = σ w → (split g).1 = 1)
    (hs : ∀ g : G, ContMDiff J J ∞ (fun x : X => g • x))
    {U : Set (S × V)} (hU : IsOpen U) (hu : (1,w) ∈ U)
    (hf : ContMDiffOn (I.prod 𝓘(ℝ, V)) J ∞ (extend split σ) U)
    (L : TangentSpace (I.prod 𝓘(ℝ, V)) ((1:S),w) ≃L[ℝ]
      TangentSpace J (extend split σ (1,w)))
    (hL : L.toContinuousLinearMap = mfderiv (I.prod 𝓘(ℝ, V)) J (extend split σ) (1,w)) :
    ∃ r : ℝ, r ≤ R ∧
      ∃ e : PartialDiffeomorph (I.prod 𝓘(ℝ, V)) J (S × V) X ∞,
        IsTube split σ rot w r e :=
  tube split σ hR rot hrot heq hstab hs (transverse hf hU hu L hL)

end P4

#check P4.tube_of_derivative
#print axioms P4.tube_of_derivative
