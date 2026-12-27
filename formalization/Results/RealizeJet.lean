import Results.NewtonCoverDescent
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input
open PentagonToric (Vec)
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 800000
variable {J X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : Cover J X Plane} {α : ℝ}

lemma field_cont {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u : Lifted.Field (A.weight α) Y) (i : J) (ha : 0 < α) :
    ContinuousOn (fun w => u.val.1 (A.coord i w)) (A.U i) := by
  intro x hx
  have ht : Tendsto (fun w => dist w x) (𝓝 x) (𝓝 0) :=
    by simpa using (continuous_id.dist (continuous_const (y:=x))).tendsto x
  have ht' : Tendsto (fun w => ‖u‖ * dist w x ^ α) (𝓝[A.U i] x) (𝓝 0) :=
    by simpa using ((ht.rpow_const_nhds_zero ha).const_mul ‖u‖).mono_left (nhdsWithin_le_nhds (s:=A.U i))
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht'
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [dist_eq_norm,A.coord_in _ _ hw,A.coord_in _ _ hx]
  exact A.holder u ⟨i,w,hw⟩ ⟨i,x,hx⟩ rfl

lemma jet_c2 (u : A.TwoSpace α) (i : J) (ha : 0 < α) :
    ContDiffOn ℝ 2 (fun w => u.val.1.val.val.1 (A.coord i w)) (A.U i) := by
  have h₁ (w) (hw : w ∈ A.U i) := (u.property i w hw).1
  have h₂ (w) (hw : w ∈ A.U i) := (u.property i w hw).2
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=1) (A.op i)).2
  refine ⟨fun w hw => (h₁ w hw).differentiableAt.differentiableWithinAt,by simp,?_⟩
  suffices h : ContDiffOn ℝ 1 (fun w => u.val.2.1.val.1 (A.coord i w)) (A.U i) from
    h.congr (fun w hw => (h₁ w hw).fderiv)
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=0) (A.op i)).2
  refine ⟨fun w hw => (h₂ w hw).differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  exact (field_cont (A:=A) u.val.2.2 i ha).congr (fun w hw => (h₂ w hw).fderiv)

variable {B : Cover J Z4 Plane}
def jetValue (u : B.TwoSpace α) := descend (B.inclusion α u)

theorem lifted_c2 (u : B.TwoSpace α) (i : J) (ha : 0 < α) :
    ContDiffOn ℝ 2 (jetValue u ∘ B.proj i) (B.U i) := by
  refine (jet_c2 (A:=B) u i ha).congr ?_
  intro w hw
  rw [B.coord_in _ _ hw]
  exact descend_site (B.inclusion α u) ⟨i,w,hw⟩

#print axioms lifted_c2
end PolarVolumes.LocalLift