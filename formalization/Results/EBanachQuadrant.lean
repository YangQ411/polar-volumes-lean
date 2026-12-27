import Results.EBanachGlue

noncomputable section
namespace PolarVolumes.LocalLift.Seeley
open Filter Set Axis
open scoped ContDiff Topology
set_option maxHeartbeats 1350000

namespace DilationRule
variable (W : DilationRule)

theorem extend_vanishes (k : ℕ) {s : Set ℝ} {f : XY → ℝ} (hf : vanishes (right s) f) :
    vanishes (whole s) (W.extend k f) := by
  obtain ⟨R,hR⟩ := hf
  refine ⟨R,fun x hx h => ?_⟩
  rcases le_total 0 x.1 with he|he
  · exact (W.extend_right k f s ⟨he,hx.2⟩).trans (hR x ⟨he,hx.2⟩ h)
  · have hl : x ∈ left s := ⟨he,hx.2⟩
    rw [W.extend_left k f s hl]
    unfold mirror
    have hh : (∑' _i : Node, (0:ℝ)) = 0 := tsum_zero
    refine Eq.trans ?_ hh
    apply tsum_congr
    intro i
    rw [hR _ (W.scale_maps s i hl) (h.trans_le ((scale_bounds (W.neg i)).2 x)),mul_zero]

theorem extend_smooth (k : ℕ) {U s : Set ℝ} (hu : IsOpen U) (hc : Convex ℝ U) (hs : closure U = s)
    (hd : UniqueDiffOn ℝ (right s)) (hw : UniqueDiffOn ℝ (whole s)) {f : XY → ℝ}
    (hf : ContDiffOn ℝ ∞ f (right s)) (h0 : vanishes (right s) f) :
    ContDiffOn ℝ ∞ (W.extend k f) (whole s) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f k with
  | zero =>
    have h : ContinuousOn (W.extend k f) (whole s) :=
      fun x _ => (W.extend_deriv k hu hc hs hd hf h0 x).continuousWithinAt
    simpa using h
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hw]
    have H (v : XY) (m : ℕ) : ContDiffOn ℝ n (W.extend m (part f s v)) (whole s) := by
      apply ih
      · exact (hf.fderivWithin hd (m:=∞) (by simp)).clm_apply contDiffOn_const
      · obtain ⟨R,hR⟩ := h0.deriv
        exact ⟨R,fun x hx h => by rw [part,hR x hx h];rfl⟩
    refine ⟨fun x _ => (W.extend_deriv k hu hc hs hd hf h0 x).differentiableWithinAt,by simp,?_⟩
    have hG : ContDiffOn ℝ n (fun x => combine (W.extend (k+1) (part f s (1,0)) x)
        (W.extend k (part f s (0,1)) x)) (whole s) :=
      ((H _ _).smul contDiffOn_const).add ((H _ _).smul contDiffOn_const)
    exact hG.congr fun x hx => (W.extend_deriv k hu hc hs hd hf h0 x).fderivWithin (hw x hx)

end DilationRule

theorem quadrant_extension {f : XY → ℝ} (hf : ContDiffOn ℝ ∞ f closedQ)
    (h0 : vanishes closedQ f) :
    ∃ g : XY → ℝ, ContDiff ℝ ∞ g ∧ EqOn g f closedQ := by
  obtain ⟨b,c,hb,hc,hm⟩ := moments
  let W : DilationRule := ⟨b,c,hb,hc,hm⟩
  let g := W.extend 0 f
  have hg : ContDiffOn ℝ ∞ g (whole (Ici 0)) :=
    W.extend_smooth 0 isOpen_Ioi (convex_Ioi (0:ℝ)) (closure_Ioi 0)
      ((uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0))
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)) hf h0
  let h := g ∘ Prod.swap
  have hh : ContDiffOn ℝ ∞ h (right univ) :=
    hg.comp contDiff_swap.contDiffOn (fun _ hx => ⟨mem_univ _,hx.1⟩)
  have hl : vanishes (right univ) h := by
    obtain ⟨R,hR⟩ := W.extend_vanishes 0 (s:=Ici 0) h0
    refine ⟨R,fun x hx hu => hR x.swap ⟨mem_univ _,hx.1⟩ ?_⟩
    simpa [Prod.norm_def,max_comm] using hu
  have hE : ContDiffOn ℝ ∞ (W.extend 0 h) (whole univ) :=
    W.extend_smooth 0 isOpen_univ convex_univ closure_univ
      ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ)
      (uniqueDiffOn_univ.prod uniqueDiffOn_univ) hh hl
  rw [whole,univ_prod_univ,contDiffOn_univ] at hE
  refine ⟨W.extend 0 h ∘ Prod.swap,hE.comp contDiff_swap,fun x hx => ?_⟩
  exact (W.extend_right 0 h univ (x:=x.swap) ⟨hx.2,mem_univ _⟩).trans
    (W.extend_right 0 f (Ici 0) hx)

#print axioms quadrant_extension
end PolarVolumes.LocalLift.Seeley
