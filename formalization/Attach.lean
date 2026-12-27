import Simple
import QAttach
import Mathlib.Analysis.Normed.Module.Connected
open P2Q P2T P2Union P2Glue Set PolarVolumes.Plus.Quadratic
noncomputable section
namespace P2Add
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 32768
variable {Y : Type} [TopologicalSpace Y]
def entry {S V : Set Y} (h : S ⊆ V) : C(S,V) := ⟨Set.inclusion h,by fun_prop⟩

theorem liftPaths {S V : Set Y} (h : S ⊆ V)
    (thin : ∀ ⦃a b : S⦄ (p q : Path a b),
      (p.map (entry h).continuous).Homotopic (q.map (entry h).continuous))
    {x y : V} (p q : Path x y)
    (hp : range p ⊆ (Subtype.val ⁻¹' S)) (hq : range q ⊆ (Subtype.val ⁻¹' S)) :
    p.Homotopic q := by
  have hx : x.val ∈ S := hp ⟨0,p.source⟩
  have hy : y.val ∈ S := hp ⟨1,p.target⟩
  let lift (r : Path x y) (hr : range r ⊆ (Subtype.val ⁻¹' S)) :
      Path (⟨x.val,hx⟩ : S) ⟨y.val,hy⟩ :=
    { toFun := fun t => ⟨(r t).val,hr ⟨t,rfl⟩⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (congrArg (fun v : V => v.val) r.source)
      target' := Subtype.ext (congrArg (fun v : V => v.val) r.target) }
  exact thin (lift p hp) (lift q hq)

theorem attach {O D : Set Y} (old : SimplyConnectedSpace O)
    (op : IsOpen O) (dp : IsOpen D) (meet : PathConnectedSpace (D ∩ O : Set Y))
    (e : D ≃ₜ ℂ × ℂ × Cstar)
    (r : C(D, (D ∩ O : Set Y))) (he : ∀ x,
        (e (entry (S := D ∩ O) (V := D) inter_subset_left (r x))).2.2 = (e x).2.2) :
    SimplyConnectedSpace (O ∪ D : Set Y) := by
  let V := O ∪ D
  let S : Bool → Set V := fun b => if b then Subtype.val ⁻¹' O else Subtype.val ⁻¹' D
  let f : C(D,V) := entry subset_union_right
  let g : C(O,V) := entry subset_union_left
  let u : C(D,O) := (entry inter_subset_right).comp r
  have thin : ∀ ⦃a b : D⦄ (p q : Path a b),
      (p.map f.continuous).Homotopic (q.map f.continuous) := by
    intro a b p q
    let F : f.Homotopy (g.comp u) := (ContinuousMap.Homotopy.refl f).comp
      (slide e (ContinuousMap.id D) ((entry inter_subset_left).comp r)
        (fun x => (he x).symm))
    apply cancel (F.evalAt b)
    apply (Path.Homotopic.map_trans_evalAt F p).trans
    refine Path.Homotopic.trans ?_ (Path.Homotopic.map_trans_evalAt F q).symm
    apply Path.Homotopic.hcomp (.refl _)
    exact (SimplyConnectedSpace.paths_homotopic (p.map u.continuous) (q.map u.continuous)).map g
  apply cover S
  · rintro (_|_)
    · exact dp.preimage continuous_subtype_val
    · exact op.preimage continuous_subtype_val
  · intro x
    rcases x.property with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  · rintro (_|_)
    · let _ := starPath
      exact inUnion (S := D) (V := V) subset_union_right e.symm.pathConnectedSpace
    · exact inUnion (S := O) (V := V) subset_union_left inferInstance
  · exact inUnion (S := D ∩ O) (V := V) (fun _ h => Or.inl h.2) meet
  · rintro (_|_) x y p q hp hq
    · exact liftPaths (S := D) (V := V) subset_union_right thin p q hp hq
    · exact liftPaths (S := O) (V := V) subset_union_left
        (fun _ _ l m => (SimplyConnectedSpace.paths_homotopic l m).map g) p q hp hq

def midMove : C(Mid, (Mid ∩ U : Set X)) :=
  ⟨fun x => midOverlap.symm (0,base,(midCoord x).2.2), by fun_prop⟩
theorem middle : SimplyConnectedSpace (U ∪ Mid : Set X) := by
  apply attach simply (opens.1.union opens.2.1) (patch 1).open_source midPaths midCoord midMove
  intro x
  change (midOverlap (midOverlap.symm (0,base,(midCoord x).2.2))).2.2 = _
  rw [Homeomorph.apply_symm_apply]

def lastMove : C(Last, (Last ∩ (U ∪ Mid) : Set X)) :=
  ⟨fun x => lastOverlap.symm (⟨(1,0),by simp⟩,(lastCoord x).2.2),by fun_prop⟩
theorem punctured : PathConnectedSpace {z : ℂ × ℂ // z ≠ 0} := by
  have h : 1 < Module.rank ℝ (ℂ × ℂ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_prod, Complex.finrank_real_complex]
    norm_num
  exact isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank h 0)

theorem allCharts : SimplyConnectedSpace (U ∪ Mid ∪ Last : Set X) := by
  let _ := starPath
  let _ := punctured
  apply attach middle ((opens.1.union opens.2.1).union (patch 1).open_source)
    (patch 2).open_source lastOverlap.symm.pathConnectedSpace lastCoord lastMove
  intro x
  change (lastOverlap (lastOverlap.symm (⟨(1,0),by simp⟩,(lastCoord x).2.2))).2 = _
  rw [Homeomorph.apply_symm_apply]

theorem full : SimplyConnectedSpace X := by
  have h := allCharts
  change SimplyConnectedSpace (A ∪ B ∪ Mid ∪ Last : Set X) at h
  rw [coverAll] at h
  exact (Homeomorph.Set.univ X).symm.toHomotopyEquiv.simplyConnectedSpace

#check entry
#print axioms entry
#check liftPaths
#print axioms liftPaths
#check attach
#print axioms attach
#check midMove
#print axioms midMove
#check middle
#print axioms middle
#check lastMove
#print axioms lastMove
#check punctured
#print axioms punctured
#check allCharts
#print axioms allCharts
#check full
#print axioms full
end P2Add
