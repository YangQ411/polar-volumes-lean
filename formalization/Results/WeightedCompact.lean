import Results.Samples
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section
namespace PolarVolumes.Transverse.Compactness
open Area MeasureTheory Set Filter Oscillation Metric
open scoped Topology ContDiff

variable {K : Set Plane} {a ρ C M : ℝ}
    {H : Type} [NormedAddCommGroup H] {S : Set H}

/-- Finite precision in finitely many bounded samples is sufficient. -/
lemma finite_precision
    (h : ∀ ε > (0:ℝ), ∃ (Y : Set Plane), Y.Finite ∧
      ∃ (F : S → Y → ℝ) (R d : ℝ), 0 < d ∧
      (∀ u i, |F u i| ≤ R) ∧
      (∀ u v, (∀ i, |F u i - F v i| ≤ d) → dist (u:H) (v:H) < ε)) :
    TotallyBounded S := by
  apply Metric.totallyBounded_of_finite_discretization
  intro ε he
  obtain ⟨Y,hY,F,R,d,hd,hb,hs⟩ := h ε he
  letI := hY.fintype
  obtain ⟨Z,_,hz,hc⟩ := (isCompact_closedBall (0:Y → ℝ) |R|).finite_cover_balls
    (show 0 < d/2 by positivity)
  have ex (u : S) : ∃ z : Z, dist (F u) z.val < d/2 := by
    have hh : F u ∈ closedBall (0:Y → ℝ) |R| := by
      rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      exact fun i => (hb u i).trans (le_abs_self _)
    obtain ⟨z,hz',hv⟩ := mem_iUnion₂.mp (hc hh)
    exact ⟨⟨z,hz'⟩,hv⟩
  choose index hh using ex
  refine ⟨Z,hz.fintype,index,fun u v huv => hs u v ?_⟩
  intro i
  have h1 := hh u
  rw [huv] at h1
  have h2 := dist_triangle_right (F u) (F v) (index v).val
  have h3 := dist_le_pi_dist (F u) (F v) i
  rw [Real.dist_eq] at h3
  linarith [hh v]

lemma choose_scale (ρ M C ε : ℝ) (hr : 0 < ρ) (he : 0 < ε) (K : Set Plane) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/2 ∧
     volume.real K * (2 * volume.real (closedBall (0:Plane) ρ) * a^2) +
      2 * (volume.real (closedBall (0:Plane) (2*ρ)) *
        (16 * a^2 * Metric.diam K^2 * C * M)) <
      volume.real (closedBall (0:Plane) ρ) * ε^2 := by
  have hm : 0 < volume.real (closedBall (0:Plane) ρ) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:Plane) hr).ne'
      (isCompact_closedBall _ _).measure_ne_top
  let F := fun a : ℝ =>
    volume.real K * (2 * volume.real (closedBall (0:Plane) ρ) * a^2) +
      2 * (volume.real (closedBall (0:Plane) (2*ρ)) * (16 * a^2 * Metric.diam K^2 * C * M))
  have hf : Continuous F := by unfold F; fun_prop
  have h0 : F 0 < volume.real (closedBall (0:Plane) ρ) * ε^2 := by
    simp only [F,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul,add_zero]
    positivity
  have h' := (hf.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually (gt_mem_nhds h0)
  have h₂ : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have h₃ : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1/2 :=
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num) : ∀ᶠ a : ℝ in 𝓝 0, a < 1/2).filter_mono nhdsWithin_le_nhds
  obtain ⟨a,ha,hb,hh⟩ := (h₂.and (h₃.and h')).exists
  exact ⟨a,ha,hb.le,hh⟩

theorem compact_family (h : Convex ℝ K) (hk : IsCompact K)
    (hr : 0 < ρ) (hs : closedBall 0 (2*ρ) ⊆ K)
    (hc : 0 ≤ C)
    (f : S → Plane → ℝ)
    (hf : ∀ u, ContDiff ℝ 1 (f u))
    (hm : ∀ u, (∫ x in K, f u x ^ 2) ≤ M)
    (hd : ∀ u v : S, dist (u:H) (v:H)^2 ≤ (∫ x in K, (f u x - f v x)^2))
    (hw : ∀ u v, ∃ G : Plane → ℝ, Continuous G ∧ (∀ z, 0 ≤ G z) ∧ (∫ z in K, G z) ≤ M ∧
      ∀ q ∈ closedBall 0 (2*ρ), ∀ x ∈ K, ∀ t ∈ Icc (0:ℝ) (1/2),
        t^2 * ‖fderiv ℝ (f u - f v) (path x q t)‖^2 ≤ C * G (path x q t)) :
    TotallyBounded S := by
  apply finite_precision
  intro ε he
  obtain ⟨a,ha,ha',hsz⟩ := choose_scale ρ M C ε hr he K
  obtain ⟨Y,hy,hfin,ht⟩ := finite_test h hk hr hs ha ha'
  let B := closedBall (0:Plane) ρ
  let m := volume.real B
  have hm' : 0 < m := ENNReal.toReal_pos (measure_closedBall_pos volume (0:Plane) hr).ne'
    (isCompact_closedBall _ _).measure_ne_top
  have hB : IsCompact B := isCompact_closedBall _ _
  have hsub : B ⊆ K := (closedBall_subset_closedBall (show ρ ≤ 2*ρ by linarith)).trans hs
  let F := fun (u : S) (y : Y) => sample B a (f u) y.val
  refine ⟨Y,hfin,F,Real.sqrt (m * (M/a^4)),m*a,by positivity,?_,?_⟩
  · intro u i
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have hv := sample_bound h hk hsub hB hm' (hf u).continuous ha ha' (hy i.property)
    exact hv.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (hm u) (by positivity)) hm'.le)
  intro u v huv
  obtain ⟨G,hg,hg',hgm,hb⟩ := hw u v
  have htest (y : Plane) (hy' : y ∈ Y) :
      |sample B a (f u - f v) y| ≤ m*a := by
    have hi (w : S) : IntegrableOn (fun q => f w (path y q a)) B volume := by
      have := (hf w).continuous
      have c : Continuous (fun q => f w (path y q a)) := by unfold path; fun_prop
      exact c.continuousOn.integrableOn_compact hB
    simp only [sample,Pi.sub_apply,integral_sub (hi u) (hi v)]
    exact huv ⟨y,hy'⟩
  have Ht := ht (f u - f v) G C a ((hf u).sub (hf v)) hg hg' hc
    (fun q hq x hx t hta => hb q hq x hx t ⟨hta.1,hta.2.trans ha'⟩) htest
  have hsq : m * dist (u:H) (v:H)^2 < m * ε^2 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hd u v) hm'.le) ?_
    refine lt_of_le_of_lt Ht (lt_of_le_of_lt ?_ hsz)
    have : 0 ≤ volume.real (closedBall (0:Plane) (2*ρ)) := by positivity
    gcongr
  nlinarith [lt_of_mul_lt_mul_left hsq hm'.le]


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℝ H] [CompleteSpace H]

theorem compact_embedding (h : Convex ℝ K) (hk : IsCompact K)
    (hr : 0 < ρ) (hs : closedBall 0 (2*ρ) ⊆ K) (hc : 0 ≤ C)
    (J : E →L[ℝ] H) (D : Submodule ℝ E) (hD : Dense (D : Set E))
    (f : D →ₗ[ℝ] Plane → ℝ) (hf : ∀ u, ContDiff ℝ 1 (f u))
    (he : ∀ u, (∫ x in K, f u x ^ 2) = ‖J u‖^2)
    (hj : ∀ u, ‖J u‖ ≤ ‖u‖)
    (hw : ∀ u, ∃ G : Plane → ℝ, Continuous G ∧ (∀ z, 0 ≤ G z) ∧ (∫ z in K, G z) ≤ ‖u‖^2 ∧
      ∀ q ∈ closedBall 0 (2*ρ), ∀ x ∈ K, ∀ t ∈ Icc (0:ℝ) (1/2),
        t^2 * ‖fderiv ℝ (f u) (path x q t)‖^2 ≤ C * G (path x q t)) :
    IsCompactOperator J := by
  let U := ball (0:E) 1
  let S := J '' (U ∩ (D : Set E))
  have hex (x : S) : ∃ u : D, ‖u‖ < 1 ∧ J u = x.val := by
    obtain ⟨u,⟨h1,h2⟩,hu⟩ := x.property
    exact ⟨⟨u,h2⟩,by simpa [U,mem_ball] using h1,hu⟩
  choose u hu hu' using hex
  have ht : TotallyBounded S := by
    refine compact_family (S:=S) (M:=4) h hk hr hs hc (fun x => f (u x)) (fun x => hf _) ?_ ?_ ?_
    · intro x
      rw [he]
      have h1 : ‖J ↑(u x)‖ ≤ ‖u x‖ := hj _
      nlinarith [hu x,norm_nonneg (J ↑(u x))]
    · intro x y
      rw [dist_eq_norm,← hu' x,← hu' y,← map_sub]
      exact le_of_eq (by simpa [map_sub] using (he (u x-u y)).symm)
    · intro x y
      obtain ⟨G,hg,hn,hi,hb⟩ := hw (u x-u y)
      rw [map_sub] at hb
      exact ⟨G,hg,hn,hi.trans (by
        nlinarith [hu x,hu y,norm_sub_le (u x) (u y),norm_nonneg (u x-u y)]),hb⟩
  refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact J).mpr
    ⟨U,ball_mem_nhds _ (by norm_num),closure S,isCompact_iff_totallyBounded_isComplete.mpr
      ⟨ht.closure,isClosed_closure.isComplete⟩,?_⟩
  have sub : U ⊆ closure (U ∩ (D : Set E)) := by
    intro x hx
    apply _root_.mem_closure_iff.mpr
    intro V hv hx'
    obtain ⟨y,⟨hy,hU⟩,hd⟩ := _root_.mem_closure_iff.mp (hD x) (V ∩ U)
      (hv.inter isOpen_ball) ⟨hx',hx⟩
    exact ⟨y,hy,hU,hd⟩
  exact (image_mono sub).trans (image_closure_subset_closure_image J.continuous)

#print axioms compact_embedding
end PolarVolumes.Transverse.Compactness
