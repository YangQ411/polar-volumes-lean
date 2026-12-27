import Results.DEnergyGerm
import Results.DBoundPartition
import Results.DEnergyPair
import Results.DGeoSpec
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 360000

variable {ι I : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane} {α : ℝ}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (hk : IsCompact (body v z)) (H : Genuine v z A) (ha : 0 < α)
    (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
    (hf : ∀ y ∈ interior (body v z), ∀ ξ,
      ‖W y ξ‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) ξ)
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (hL : GeometricOperator v F z k α L) (u : A.TwoSpace α)
    (x : space hk W hw) (hmass : ⇑(J hk W hw x) =ᵐ[volume.restrict (body v z)] jetValue u)

include height hv dh dk hd hf hL hmass in
theorem Genuine.operator_local (i : I) {s : Set Plane} (a : LiftDomain v z s)
    (hs : IsOpen s) (hdomain : A.U i = domain a.T a.q₀ s)
    (hproj : A.proj i = liftPoint a.T a.q₀) (θ : tests) (ht : tsupport θ.val ⊆ s) :
    ⟪H.load hk ha (L u),Model.A hk θ⟫ = -⟪x.val.snd,derivL W hk hw θ⟫ := by
  let U := Weight.asBarrier v F z h k hv dh dk hd height hk
  let S := remainder v F z a.T a.q₀ a.i a.j k
  have hK : s ∩ sector a.T a.q₀ ⊆ body v z := by
    rw [Patch.sector_eq v z a.patch s a.corner_in]; exact inter_subset_right
  have hK' : body v z ∩ s ⊆ sector a.T a.q₀ := by
    intro q hq
    exact (show q ∈ s ∩ sector a.T a.q₀ from by
      rw [Patch.sector_eq v z a.patch s a.corner_in]; exact ⟨hq.2,hq.1⟩).2
  have hf' (q) (hq : q ∈ interior (body v z)) (ξ : DualPlane) :
      ‖W q ξ‖^2 = cotNorm (fderiv ℝ U.g q) ξ := by
    change _ = cotNorm (fderiv ℝ (Weight.grad v F z k) q) ξ
    rw [Weight.hessian v F z k hv dk q hq,hf q hq]
  obtain ⟨hN,⟨l,hpos,hel⟩,hc⟩ := a.patch.geometry hv dk hd U rfl (s:=s) a.compact a.valid
  have hdiv := hL u i a hs hdomain hproj
  have hjet := lifted_c2 u i ha
  rw [hdomain,hproj] at hdiv hjet
  exact graph_pair_load U a.T a.q₀ S hs hK hK' hN hk W hw hf' hpos hel hc a.compact
    x hjet hmass _ (H.load_eq hk ha (L u)) hdiv θ ht


include height hv dh dk hd hf hL hmass in
/-- The compatible divergence is the negative energy pairing for every
admissible test. The graph representative is specified only by its mass. -/
theorem Genuine.operator_weak (Y : space hk W hw) :
    ⟪H.load hk ha (L u),J hk W hw Y⟫ = -energy (J hk W hw) x Y := by
  symm
  refine weakGraph_all hk W hw ?_ Y
  intro θ
  choose s ho a hu hp using H.1
  have hm : body v z ⊆ ⋃ i, s i := by
    rw [← H.2]
    rintro _ ⟨b,rfl⟩
    apply mem_iUnion.mpr
    refine ⟨b.i,?_⟩
    have hx := b.hx
    rw [hu] at hx
    rw [Cover.point,hp]
    exact hx
  obtain ⟨M,hM,i,p,ht,he⟩ := partition_test hk s ho hm θ
  exact sum_pair hk W hw θ p (fun j => H.operator_local height hv h k dh dk hd hk ha W hw hf
    L hL u x hmass (i j) (a (i j)) (ho (i j)) (hu (i j)) (hp (i j)) (p j) (ht j)) he

#check @Genuine.operator_weak
#print axioms Genuine.operator_local
#print axioms Genuine.operator_weak
end PolarVolumes.LocalLift
