import Results.RealizeDescent
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace PolarVolumes.LocalLift.Seeley
open Area Transverse Set Filter Input
open scoped Topology ContDiff
set_option maxHeartbeats 1100000

variable {K : Set Plane} {f : Plane → Plane}

theorem interior_dense (H : Target K) : closure (interior K) = K := by
  rw [H.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,H.inside⟩,
    H.compact.isClosed.closure_eq]

theorem nonsingular {x : Plane} (hf : ContDiffAt ℝ ∞ f x) (hd : 0 < (fderiv ℝ f x).det) :
    ∃ e : Plane ≃L[ℝ] Plane, HasFDerivAt f (e : Plane →L[ℝ] Plane) x := by
  let D := fderiv ℝ f x
  have hu : IsUnit (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      D.toLinearMap).det := by
    rw [LinearMap.det_toMatrix]
    exact isUnit_iff_ne_zero.mpr hd.ne'
  exact ⟨(LinearEquiv.ofIsUnitDet hu).toContinuousLinearEquiv,
    (hf.differentiableAt (by simp)).hasFDerivAt⟩

/-- The good relation on pairs is open along the compact square. Its tube
provides a single ambient neighborhood where the map is injective. -/
theorem injective_neighborhood (H : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hd : ∀ x ∈ K, 0 < (fderiv ℝ f x).det) (hi : InjOn f K) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ InjOn f U := by
  let S : Set (Plane × Plane) := {p | f p.1 = f p.2 → p.1 = p.2}
  have h : K ×ˢ K ⊆ interior S := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [mem_interior_iff_mem_nhds]
    by_cases he : x = y
    · subst y
      obtain ⟨d,h⟩ := nonsingular (hf x hx) (hd x hx)
      let e := (hf x hx).toOpenPartialHomeomorph f h (by simp)
      have hs : x ∈ e.source := (hf x hx).mem_toOpenPartialHomeomorph_source h (by simp)
      refine mem_of_superset ((e.open_source.prod e.open_source).mem_nhds
        (show (x,x) ∈ e.source ×ˢ e.source from ⟨hs,hs⟩)) ?_
      exact fun p hp hh => e.injOn hp.1 hp.2 hh
    · have ht : ContinuousAt (fun p : Plane × Plane => f p.1 - f p.2) (x,y) :=
        ((hf x hx).continuousAt.comp continuousAt_fst).sub
          ((hf y hy).continuousAt.comp continuousAt_snd)
      have hh := ht.eventually_ne (y:=0) (sub_ne_zero.mpr (fun h => he (hi hx hy h)))
      exact hh.mono fun p hp he => False.elim (hp (sub_eq_zero.mpr he))
  obtain ⟨U,V,hu,hv,hku,hkv,huv⟩ := generalized_tube_lemma H H isOpen_interior h
  exact ⟨U ∩ V,hu.inter hv,subset_inter hku hkv,fun x hx y hy he =>
    (show (x,y) ∈ S from interior_subset (huv ⟨hx.1,hy.2⟩)) he⟩

theorem inverse_smooth (H : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hd : ∀ x ∈ K, 0 < (fderiv ℝ f x).det) (hb : BijOn f K K) :
    ∃ g : Plane → Plane, (∀ x ∈ K, ContDiffAt ℝ ∞ g x) ∧ LeftInvOn g f K ∧ RightInvOn g f K := by
  obtain ⟨U,hu,hku,hi⟩ := injective_neighborhood H hf hd hb.injOn
  let g := Function.invFunOn f U
  have hl : LeftInvOn g f U := hi.leftInvOn_invFunOn
  refine ⟨g,?_,fun _ hx => hl (hku hx),?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hb.surjOn hy
    obtain ⟨d,h⟩ := nonsingular (hf x hx) (hd x hx)
    let e := (hf x hx).toOpenPartialHomeomorph f h (by simp)
    have hs : x ∈ e.source := (hf x hx).mem_toOpenPartialHomeomorph_source h (by simp)
    have ht : f x ∈ e.target := e.map_source hs
    have he : ContDiffAt ℝ ∞ e.symm (f x) := (hf x hx).to_localInverse h (by simp)
    have hw : U ∈ 𝓝 (e.symm (f x)) := by
      rw [show e.symm (f x) = x from e.left_inv hs]
      exact hu.mem_nhds (hku hx)
    apply he.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds ht,he.continuousAt.preimage_mem_nhds hw] with z hz hu'
    exact (congrArg g (show f (e.symm z) = z from e.right_inv hz).symm).trans (hl hu')
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hb.surjOn hy
    exact congrArg f (hl (hku hx))

#print axioms inverse_smooth
end PolarVolumes.LocalLift.Seeley
