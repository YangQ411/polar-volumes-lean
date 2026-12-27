import Geo.RankSide
import Linear

open P3A P2B P3 Set
open scoped Manifold ContDiff
noncomputable section
namespace Geo

variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V X]
  [IsManifold 𝓘(ℝ,V) ∞ X] [CompleteSpace V]

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 3000

theorem linearizeImage (hs : Smooth2 X V) (A : Atlas T X V) (p : X)
    (hc : A.c p = chartAt V p)
    (f : K2 →* T) (cont : Continuous f)
    (range : ∀ t : T, t ∈ MulAction.stabilizer T p ↔ ∃ h, f h = t) :
    ∃ e : OpenPartialHomeomorph X V, Good p e ∧
      ∀ k : MulAction.stabilizer T p, ∀ y ∈ e.source, k.val • y ∈ e.source ∧
        e (k.val • y) = jet A p k.val (e y) := by
  letI : MulAction K2 X := MulAction.compHom X f
  letI : ContMDiffSMul tmodel 𝓘(ℝ,V) ∞ K2 X := ⟨hs f cont⟩
  have fix (h : K2) : h • p = p := (range (f h)).mpr ⟨h,rfl⟩
  obtain ⟨σ,e,_,hp,h0,h1,h2,he,hσ,hd⟩ :=
    TauCeti.exists_equivariant_contMDiff_chart_of_compactSpace
      (I := 𝓘(ℝ,V)) (n := ⊤) tmodel (by simp) fix
  refine ⟨e,⟨hp,h0,h1,h2,hd⟩,?_⟩
  intro k y hy
  obtain ⟨h,hh⟩ := (range k.val).mp k.property
  rw [← hh]
  refine ⟨(he h y hy).1,?_⟩
  change e (h • y) = jet A p (f h) (e y)
  rw [(he h y hy).2,hσ]
  have hem : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) (fun z : X => h • z) p :=
    (show ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fun z : X => h • z) from
      (hs f cont).comp (contMDiff_const (c := h) |>.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  rw [hem.mfderiv_abuse, ModelWithCorners.range_eq_univ, fderivWithin_univ,
    writtenInExtChartAt, fix, jet,hc]
  rfl


theorem linearizeFree (hs : Smooth2 X V) (A : Atlas T X V) (p : X)
    (hc : A.c p = chartAt V p) (hf : MulAction.stabilizer T p = ⊥) :
    ∃ e : OpenPartialHomeomorph X V, Good p e := by
  have hr (t : T) : t ∈ MulAction.stabilizer T p ↔ ∃ h, (1 : K2 →* T) h = t := by
    rw [hf,Subgroup.mem_bot]
    exact ⟨fun ht => ⟨1,ht.symm⟩,fun ⟨_,ht⟩ => ht.symm⟩
  obtain ⟨e,h,_⟩ := linearizeImage hs A p hc 1 continuous_const hr
  exact ⟨e,h⟩

theorem linearizeSide (hs : Smooth2 X V) (A : Atlas T X V) (p : X)
    (hc : A.c p = chartAt V p) {S : Submodule ℝ (E 3)}
    (B : SideSplit (MulAction.stabilizer T p) S) :
    ∃ e : OpenPartialHomeomorph X V, Good p e ∧
      ∀ k : MulAction.stabilizer T p, ∀ y ∈ e.source, k.val • y ∈ e.source ∧
        e (k.val • y) = jet A p k.val (e y) := by
  let f : K2 →* T := MonoidHom.mk' (fun h : K2 => (B.e.symm h.1).val)
    (by intro a b; rw [Prod.fst_mul,map_mul]; rfl)
  have cont : Continuous f := continuous_subtype_val.comp (B.e.symm.continuous.comp continuous_fst)
  apply linearizeImage hs A p hc f cont
  intro t
  constructor
  · intro ht
    refine ⟨(B.e ⟨t,ht⟩,1),?_⟩
    change (B.e.symm (B.e ⟨t,ht⟩)).val = _
    rw [B.e.symm_apply_apply]
  · rintro ⟨h,rfl⟩
    exact (B.e.symm h.1).property

end Geo
#print axioms Geo.linearizeFree
#print axioms Geo.linearizeSide
