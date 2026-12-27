import Results.FLimitShift
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000


/-- Compactness of the fixed target and uniqueness of the supporting
covector give convergence of the actual gradients at every primal point. -/
theorem gradient_of_values {K : Set Plane} (T : Target K)
    {f : ℕ → Plane → ℝ} {p : ℕ → Plane → Plane} {u : Plane → ℝ} {q : Plane → Plane}
    (hf : ∀ n, Primal K (f n) (p n)) (P : Primal K u q)
    (he : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x))) (x : Plane) :
    Tendsto (fun n => p n x) atTop (𝓝 (q x)) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro l hl
  have hm : K ∈ l.map (fun n => p n x) := by
    apply Ultrafilter.mem_map.mpr
    refine Eventually.of_forall (f:=(l : Filter ℕ)) fun n => interior_subset ?_
    rw [← (hf n).image T]
    exact mem_range_self x
  obtain ⟨r,_,hL⟩ := T.compact.ultrafilter_le_nhds' _ hm
  have ht : Tendsto (fun n => p n x) (l : Filter ℕ) (𝓝 r) := hL
  have hmin (y : Plane) : tilt u r x ≤ tilt u r y := by
    by_cases hy : x = y
    · rw [hy]
    have hd : Continuous (fun z => dot z (y-x)) := by unfold dot; fun_prop
    have hh : dot r (y-x) ≤ u y - u x :=
      le_of_tendsto_of_tendsto' ((hd.tendsto _).comp ht)
        (((he y).sub (he x)).mono_left hl) (fun n =>
          (support_of_strict (hf n).strict (hf n).directional x y hy).le)
    simp only [tilt,dot,Pi.sub_apply] at hh ⊢
    linarith
  have hd : IsLocalMin (fun y => u y - cot r y) x := Eventually.of_forall hmin
  have h₀ := sub_eq_zero.mp (hd.hasFDerivAt_eq_zero ((P.grad x).sub (cot r).hasFDerivAt))
  have eq : q x = r := by
    have h (d : Plane) : dot (q x) d = dot r d := congrArg (fun L : Plane →L[ℝ] ℝ => L d) h₀
    exact plane_ext (by simpa [dot] using h ![1,0]) (by simpa [dot] using h ![0,1])
  rwa [eq]

#print axioms gradient_of_values
end PolarVolumes.LocalLift
