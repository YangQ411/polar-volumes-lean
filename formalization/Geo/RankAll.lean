import Geo.RankGram
import Geo.RankLinear

noncomputable section
open Set P2B P3A Module Submodule Filter Topology
namespace Geo
open P3 P6
open scoped Manifold ContDiff
variable {X V : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [MulAction T X] [ContinuousSMul T X] [FaithfulSMul T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

namespace Base
variable (d : Base X V)

set_option maxHeartbeats 2000000

variable (C : P3.ConeData V) (b : E 3)


set_option synthInstance.maxSize 3000

/-- The full group is connected at every tested point. This argument
does not assume that a corner occurs anywhere on the manifold. -/
theorem connected (a : d.Adapted C b) : ConnectedSpace d.H := by
  obtain ⟨h,hb⟩ := d.actual C b a
  rcases (d.classified C b a).2 with hr | hr | hr
  · have hz := d.free h hr
    rw [hz]
    infer_instance
  · exact (d.side h hr).1
  · exact ((d.point hr).corner b hb).2.2.1

/-- The full stabilizer is the image of a compact auxiliary group with a
fixed smooth model. This permits a single linearization argument for all
three cases. The auxiliary group need not act effectively. -/
theorem compactParam (a : d.Adapted C b) :
    ∃ f : K2 →* T, Continuous f ∧ ∀ t : T, t ∈ d.H ↔ ∃ h, f h = t := by
  obtain ⟨h,hb⟩ := d.actual C b a
  rcases (d.classified C b a).2 with hr | hr | hr
  · refine ⟨1,continuous_const,?_⟩
    intro t
    rw [d.free h hr,Subgroup.mem_bot]
    exact ⟨fun ht => ⟨1,ht.symm⟩,fun ⟨_,ht⟩ => ht.symm⟩
  · obtain ⟨_,_,B,_⟩ := d.side h hr
    let f : K2 →* T := MonoidHom.mk' (fun k : K2 => (B.e.symm k.1).val)
      (by intro u v; rw [Prod.fst_mul,map_mul]; rfl)
    refine ⟨f,continuous_subtype_val.comp (B.e.symm.continuous.comp continuous_fst),?_⟩
    intro t
    constructor
    · intro ht
      refine ⟨(B.e ⟨t,ht⟩,1),?_⟩
      change (B.e.symm (B.e ⟨t,ht⟩)).val = _
      rw [B.e.symm_apply_apply]
    · rintro ⟨k,rfl⟩
      exact (B.e.symm k.1).property
  · obtain ⟨_,_,_,D,L,B,_⟩ := (d.point hr).corner b hb
    let f := emb2 (coordinates B)
    have eq (k : K2) : f k = B.Q (1,fun i => if i = 0 then k.1 else k.2) := rfl
    have cont : Continuous f := by
      simp_rw [funext eq]
      exact B.Q.continuous.comp (continuous_const.prodMk (continuous_pi fun i => by
        by_cases hi : i = 0 <;> simp [hi] <;> fun_prop))
    refine ⟨f,cont,?_⟩
    intro t
    constructor
    · intro ht
      let x := B.e ⟨t,ht⟩
      refine ⟨(x 0,x 1),?_⟩
      have ex : (fun i : Fin 2 => if i = 0 then x 0 else x 1) = x := by
        funext i; fin_cases i <;> rfl
      rw [eq,ex,B.split_eq,map_one,one_mul]
      exact congrArg Subtype.val (B.e.symm_apply_apply ⟨t,ht⟩)
    · rintro ⟨k,rfl⟩
      rw [eq]
      exact (B.inStabilizer _ _).mpr rfl

theorem linearized [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X] [CompleteSpace V]
    (a : d.Adapted C b) (hs : Smooth2 X V) (hc : d.A.c d.p = chartAt V d.p) :
    ∃ e : OpenPartialHomeomorph X V, Good d.p e ∧
      ∀ k : d.H, ∀ y ∈ e.source, k.val • y ∈ e.source ∧
        e (k.val • y) = jet d.A d.p k.val (e y) := by
  obtain ⟨f,hf,hr⟩ := d.compactParam C b a
  exact linearizeImage hs d.A d.p hc f hf hr

end Base
end Geo

#print axioms Geo.Base.connected
#print axioms Geo.Base.compactParam
#print axioms Geo.Base.linearized
