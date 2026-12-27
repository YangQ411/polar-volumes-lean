import Fwd.Fan
import Results.AnalyticChart
import Results.AnalyticChartStrata
import Results.PlusPaths

noncomputable section
namespace Fwd
open Sharp RoundTwo.Gen PolarVolumes
open PentagonToric (Vec)
open GoodCone (form)
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 32000
set_option synthInstance.maxHeartbeats 280000
variable {m : ℕ} {s : Param m ℤ}

theorem separates (s : Param m ℤ) (a : ℝ × Area.Plane)
    (h : ∀ i, form (ray s i) a = 0) : a = 0 := by
  have hc := h (iC m)
  have ho := h (iO m)
  have hx := h (iX m)
  simp [(anchored s).1,(anchored s).2.1,(anchored s).2.2,form] at hc ho hx
  apply Prod.ext
  · exact ho
  · apply Area.plane_ext <;> simp <;> linarith

/-- Resolve the affine function at j by the two incident directions at i. -/
theorem resolve (s : Param m ℤ) (a : ℝ × Area.Plane) (p i q j : Index m) :
    ((turn (point s) i q p : ℤ) : ℝ) * (form (ray s j) a - form (ray s i) a) =
    ((turn (point s) i q j : ℤ) : ℝ) * (form (ray s p) a - form (ray s i) a) +
    ((turn (point s) p i j : ℤ) : ℝ) * (form (ray s q) a - form (ray s i) a) := by
  simp [turn,Sharp.det,ray,form]
  ring

theorem face (hs : Strict (point s)) (a : ℝ × Area.Plane)
    (ha : a ∈ GoodCone.dual (ray s)) (hn : a ≠ 0) :
    ∃ i : Index m, ∀ j, form (ray s j) a = 0 → j = i ∨ j = σ m i := by
  by_cases e : ∃ i, form (ray s i) a = 0
  · obtain ⟨i,hi⟩ := e
    let p := (σ m).symm i
    have hp : σ m p = i := (σ m).apply_symm_apply i
    have hpi : p ≠ i := fun h => RoundTwo.Cyclic.rotate_ne m p (hp.trans h.symm)
    have hpq : p ≠ σ m i := fun h => twoStep i ((congrArg (σ m) h.symm).trans hp)
    have hpos : 0 < ((turn (point s) i (σ m i) p : ℤ) : ℝ) := by
      exact_mod_cast hs i p hpi hpq
    have nz : form (ray s p) a ≠ 0 ∨ form (ray s (σ m i)) a ≠ 0 := by
      by_contra! h
      apply hn
      apply separates s
      intro j
      have d := resolve s a p i (σ m i) j
      simp only [hi,h.1,h.2,sub_zero,mul_zero,add_zero] at d
      exact (mul_eq_zero.mp d).resolve_left hpos.ne'
    rcases nz with h|h
    · refine ⟨i,?_⟩
      intro j hj
      by_contra! bad
      have hleft : 0 < ((turn (point s) i (σ m i) j : ℤ) : ℝ) := by
        exact_mod_cast hs i j bad.1 bad.2
      have hright : 0 ≤ ((turn (point s) p i j : ℤ) : ℝ) := by
        by_cases jp : j = p
        · rw [jp]
          simp [turn,Sharp.det]
        · have t := hs p j jp (by rw [hp]; exact bad.1)
          rw [hp] at t
          exact_mod_cast t.le
      have d := resolve s a p i (σ m i) j
      simp only [hi,hj,sub_zero,mul_zero] at d
      exact (add_pos_of_pos_of_nonneg (mul_pos hleft (lt_of_le_of_ne (ha p) (Ne.symm h)))
        (mul_nonneg hright (ha _))).ne d
    · refine ⟨p,?_⟩
      intro j hj
      rw [hp]
      by_contra! bad
      have hleft : 0 ≤ ((turn (point s) i (σ m i) j : ℤ) : ℝ) := by
        by_cases jq : j = σ m i
        · rw [jq]
          simp [turn,Sharp.det,mul_comm]
        · exact_mod_cast (hs i j bad.2 jq).le
      have hright : 0 < ((turn (point s) p i j : ℤ) : ℝ) := by
        have t := hs p j bad.1 (by rw [hp]; exact bad.2)
        rw [hp] at t
        exact_mod_cast t
      have d := resolve s a p i (σ m i) j
      simp only [hi,hj,sub_zero,mul_zero] at d
      exact (add_pos_of_nonneg_of_pos (mul_nonneg hleft (ha _))
        (mul_pos hright (lt_of_le_of_ne (ha _) (Ne.symm h)))).ne d
  · exact ⟨iC m,fun j hj => False.elim (e ⟨j,hj⟩)⟩

theorem good (hs : Strict (point s)) : GoodCone.good (ray s) (σ m) := by
  intro a ha hn
  obtain ⟨i,h⟩ := face hs a ha hn
  exact ⟨i,completion s i,GoodCone.basis _ _ _ (adjacentDet s i),h⟩

def patch (hs : Strict (point s)) (i : Index m) : Analytic.Patch (ray s) where
  i := i
  j := σ m i
  c := completion s i
  hd := adjacentDet s i
  hp k h h' := by rw [turns]; exact hs i k h h'
  hc := completionZero s i
  hv := fun _ => rfl

theorem covered (hs : Strict (point s)) : Analytic.Patch.Covering (ray s) := by
  intro x
  obtain ⟨i,h⟩ := Analytic.Patch.cover_by (σ m) (patch hs) (fun _ => rfl) (fun _ => rfl)
    (good hs) x
  exact ⟨patch hs i,h⟩

theorem labels (hs : Strict (point s)) :
    Set.range (Analytic.face (v:=ray s)) = Analytic.Patch.labels (σ m) :=
  Analytic.Patch.all_labels _ (patch hs) (fun _ => rfl) (fun _ => rfl)
    (Analytic.Patch.cover_by _ _ (fun _ => rfl) (fun _ => rfl) (good hs))

#check separates
#print axioms separates
#check resolve
#print axioms resolve
#check face
#print axioms face
#check good
#print axioms good
#check patch
#print axioms patch
#check covered
#print axioms covered
#check labels
#print axioms labels
end Fwd

