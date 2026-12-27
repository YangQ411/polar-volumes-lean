import Results.DInverseForward
noncomputable section
namespace PolarVolumes.LocalLift.Inverse
open PolarVolumes.Linearization
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 14000
set_option synthInstance.maxHeartbeats 260000
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K G : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {j : E →L[ℝ] H} {e : E} {m : E →L[ℝ] ℝ} {r : ℝ}
    {R : H × ℝ →L[ℝ] E × ℝ} {q : G →L[ℝ] H} {one : G}
    {i L : K →L[ℝ] G} {n : K →L[ℝ] ℝ} {X : K → E}


theorem Realizes.equivalence [CompleteSpace K] [CompleteSpace G]
    (h : Realizes j e m q i L one n X) (hj : DenseRange j)
    (hq : Function.Injective q) (hi : Function.Injective i)
    (hR : WeakSolver j e m r R)
    {C : ℝ} (hc : ∀ x g d, Equation j e r x (q g) d →
      ∃ u, q (i u) = j x ∧ ‖u‖ ≤ C * (‖j x‖ + ‖g‖ + |d|)) :
    ∃ B : (K × ℝ) ≃L[ℝ] (G × ℝ),
      (∀ u d, B (u,d) = (L u + r • i u - d • one,n u)) ∧
      ∀ g b, let v := B.symm (g,b)
              let w := R (q g,b)
              (X v.1,v.2) = w ∧ ‖v.1‖ ≤ C*(‖j w.1‖+‖g‖+|w.2|) := by
  let T := forward i L one n r
  have identify := h.identify hj hq hR
  have hinj : Function.Injective T := by
    rintro ⟨u,d⟩ ⟨v,c⟩ he
    have e₁ := (identify u d (T (v,c)).1 (T (v,c)).2).mp he
    have e₂ := (identify v c (T (v,c)).1 (T (v,c)).2).mp rfl
    obtain ⟨e₃,e₄⟩ := Prod.mk.inj (e₁.trans e₂.symm)
    exact Prod.ext (hi (hq ((h.mass u).trans ((congrArg j e₃).trans (h.mass v).symm)))) e₄
  have hs := h.obtain_preimage hj hq hR hc
  have hsur : Function.Surjective T := by
    rintro ⟨g,b⟩
    obtain ⟨u,he,_⟩ := hs g b
    exact ⟨_,he⟩
  let B := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsur)
  refine ⟨B,fun u d => rfl,?_⟩
  intro g b
  obtain ⟨u,he,hX,hb⟩ := hs g b
  have e : B.symm (g,b) = (u,(R (q g,b)).2) :=
    B.injective ((B.apply_symm_apply (g,b)).trans he.symm)
  dsimp only
  rw [e]
  exact ⟨Prod.ext hX rfl,hb⟩

#print axioms Realizes.equivalence
end PolarVolumes.LocalLift.Inverse
