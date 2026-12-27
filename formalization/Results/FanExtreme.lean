import Results.PolarArea
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.LinearCombination

namespace PolarVolumes.Area.Fan
variable {ι : Type} [Fintype ι] [Nonempty ι] (F : Fan ι)

theorem extreme : F.body.extremePoints ℝ = Set.range F.p := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨i,rfl⟩
  rw [mem_extremePoints_iff_left]
  refine ⟨subset_convexHull ℝ _ (Set.mem_range_self i),?_⟩
  rintro x hx y hy ⟨a,b,ha,hb,hab,hxy⟩
  have tight (j : ι) (h : dot (F.p i) (F.u j) = dot (F.p j) (F.u j)) :
      dot x (F.u j) = dot (F.p i) (F.u j) := by
    have hxj := (F.mem_body_iff x).mp hx j
    have hyj := (F.mem_body_iff y).mp hy j
    unfold slack at hxj hyj
    have he : a * dot x (F.u j) + b * dot y (F.u j) = dot (F.p i) (F.u j) := by
      rw [← hxy]
      simp [dot]
      ring
    rw [h] at he ⊢
    apply le_antisymm (sub_nonneg.mp hxj)
    by_contra! hh
    have h1 := mul_lt_mul_of_pos_left hh ha
    have h2 := mul_le_mul_of_nonneg_left (sub_nonneg.mp hyj) hb.le
    have h3 := congrArg (fun c => c * dot (F.p j) (F.u j)) hab
    linarith only [h1,h2,h3,he]
  have hl := tight (F.prev i) (by rw [← F.face,F.ends])
  have hr := tight i rfl
  have hd := (F.pos i).ne'
  apply plane_ext
  · apply mul_left_cancel₀ hd
    unfold wedge
    unfold dot at hl hr
    linear_combination (F.u i 1)*hl - (F.u (F.prev i) 1)*hr
  · apply mul_left_cancel₀ hd
    unfold wedge
    unfold dot at hl hr
    linear_combination (F.u (F.prev i) 0)*hr - (F.u i 0)*hl

end PolarVolumes.Area.Fan
