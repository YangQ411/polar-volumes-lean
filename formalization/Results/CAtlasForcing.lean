import Results.CAtlasTransition
import Results.NormalizeTransfer
import Results.HolderSeries
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open PentagonToric (Vec)
open scoped Topology ContDiff
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 9000
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {z : Plane}
  {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}

theorem Genuine.local_forcing (h : Genuine v z A) (ha : 0 < α)
    (a : LiftDomain v z s) {w : Z4} (hw : y w ∈ a.D) :
    ∃ V ∈ 𝓝 (fourEquiv w), ∃ C : ℝ, 0 < C ∧ ∀ g : A.ZeroSpace α,
      Schauder.Bound V α (C * ‖g‖) (descend g ∘ liftPoint a.T a.q₀ ∘ fourEquiv.symm) := by
  let p := liftPoint a.T a.q₀
  have hq : p w ∈ range A.point := h.2.symm ▸
    (show p w ∈ body v z from a.patch.mem ⟨hw,y_quadrant w⟩)
  obtain ⟨x,hx⟩ := hq
  obtain ⟨t,ht,b,hu,hp⟩ := h.1 x.i
  obtain ⟨f,hf,ef⟩ := a.change_chart b hw
  have hxt : p w ∈ t := by
    have h' := x.hx
    rw [hu,mem_preimage] at h'
    rw [← hx,Cover.point,hp]
    exact h'
  have hf' : f w ∈ A.U x.i := by
    rw [hu,mem_preimage,show liftPoint b.T b.q₀ (f w) = p w from mem_of_mem_nhds ef]; exact hxt
  let T := f ∘ fourEquiv.symm
  have eh : Tendsto fourEquiv.symm (𝓝 (fourEquiv w)) (𝓝 w) := by
    simpa using fourEquiv.symm.continuous.tendsto (fourEquiv w)
  have he : ContDiffAt ℝ 1 T (fourEquiv w) := by
    apply ContDiffAt.comp _ _ fourEquiv.symm.contDiff.contDiffAt
    simpa using hf
  obtain ⟨K,W,hW,hL⟩ := he.exists_lipschitzOnWith
  have evt : ∀ᶠ y in 𝓝 (fourEquiv w),
      T y ∈ A.U x.i ∧ A.proj x.i (T y) = p (fourEquiv.symm y) := by
    rw [hp]
    exact eh.eventually ((hf.continuousAt.eventually ((A.op _).mem_nhds hf')).and ef)
  let V := W ∩ {y | T y ∈ A.U x.i ∧ A.proj x.i (T y) = p (fourEquiv.symm y)}
  refine ⟨V,inter_mem hW evt,1+(K:ℝ)^α,by positivity,?_⟩
  intro g
  let site := fun y (hy : y ∈ V) => (⟨x.i,T y,hy.2.1⟩ : A.Site)
  have e (y) (hy : y ∈ V) : descend g (p (fourEquiv.symm y)) = g.val.val.1 (site y hy) := by
    rw [← hy.2.2]
    exact descend_site g (site y hy)
  constructor
  · intro y _
    exact (descend_bound g _).trans (le_mul_of_one_le_left (norm_nonneg g)
      (le_add_of_nonneg_right (by positivity)))
  intro y hy y' hy'
  change |descend g (p (fourEquiv.symm y)) - descend g (p (fourEquiv.symm y'))| ≤ _
  rw [e y hy,e y' hy']
  have hK := Real.rpow_le_rpow dist_nonneg (hL.dist_le_mul y hy.1 y' hy'.1) ha.le
  rw [Real.mul_rpow (by positivity) dist_nonneg] at hK
  refine (A.holder g.val (site y hy) (site y' hy') rfl).trans ?_
  refine (mul_le_mul_of_nonneg_left hK (norm_nonneg g)).trans ?_
  rw [← mul_assoc,mul_comm ‖g‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 1)) (norm_nonneg g)) (by positivity)
#print axioms Genuine.local_forcing
end PolarVolumes.LocalLift