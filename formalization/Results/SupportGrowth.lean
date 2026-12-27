import Results.RealSolution
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section
namespace PolarVolumes.Transverse
open Area ConeHessian Set Topology

/-- Equivalent to bounded difference from the support function on a compact nonempty body. -/
structure Growth (K : Set Plane) (ψ : Plane → ℝ) : Prop where
  lower : ∃ C : ℝ, ∀ x y, y ∈ K → dot y x ≤ ψ x + C
  upper : ∃ C : ℝ, ∀ x, ∃ y ∈ K, ψ x ≤ dot y x + C

variable {K : Set Plane} {ψ : Plane → ℝ} {q : Plane → Plane} {H : Plane → Mat}

def tilt (ψ : Plane → ℝ) (p x : Plane) := ψ x - dot p x

theorem box_bound (hg : Growth K ψ) {p : Plane} (hp : p ∈ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ x : Plane, ∀ i, δ * |x i| ≤ tilt ψ p x + C := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let δ := ε/2
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨C,hC⟩ := hg.lower
  refine ⟨δ,hd,C,?_⟩
  intro x i
  have ht (t : ℝ) (ht : |t| = δ) : t * x i ≤ tilt ψ p x + C := by
    let d : Plane := fun j => if j = i then t else 0
    have hi : p + d ∈ K := by
      apply he
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,pi_norm_lt_iff hε]
      intro j
      have hh : δ < ε := by unfold δ; linarith
      simp only [d,Real.norm_eq_abs]
      split <;> simp [ht,hh,hε]
    have h := hC x _ hi
    fin_cases i <;> simp [tilt,dot,d] at h ⊢ <;> linarith
  rcases le_total 0 (x i) with h|h
  · rw [abs_of_nonneg h]
    exact ht δ (abs_of_pos hd)
  · rw [abs_of_nonpos h,mul_neg,← neg_mul]
    exact ht (-δ) (by simp [hd.le])

theorem tilt_attains (hg : Growth K ψ) (hc : Continuous ψ) {p : Plane}
    (hp : p ∈ interior K) : ∃ x, ∀ y, tilt ψ p x ≤ tilt ψ p y := by
  obtain ⟨δ,hd,C,h⟩ := box_bound hg hp
  let R := (tilt ψ p 0 + C) / δ
  let B := Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R)
  have hin (x : Plane) (hx : tilt ψ p x ≤ tilt ψ p 0) : x ∈ B := by
    have hi (i : Fin 2) : |x i| ≤ R := by
      apply (le_div_iff₀ hd).mpr
      linarith [h x i]
    exact ⟨fun i => (abs_le.mp (hi i)).1,fun i => (abs_le.mp (hi i)).2⟩
  have hc' : Continuous (tilt ψ p) := by unfold tilt dot; fun_prop
  obtain ⟨x,_,hx⟩ := (show IsCompact B from isCompact_Icc).exists_isMinOn
    ⟨0,hin 0 le_rfl⟩ hc'.continuousOn
  refine ⟨x,fun y => ?_⟩
  rcases le_total (tilt ψ p y) (tilt ψ p 0) with hy|hy
  · exact hx (hin y hy)
  · exact (hx (hin 0 le_rfl)).trans hy

def Directional (ψ : Plane → ℝ) (q : Plane → Plane) : Prop :=
  ∀ x d, HasDerivAt (fun t : ℝ => ψ (x + t • d)) (dot (q x) d) 0

theorem interior_reached (hg : Growth K ψ) (hc : Continuous ψ) (hd : Directional ψ q) :
    interior K ⊆ range q := by
  intro p hp
  obtain ⟨x,hx⟩ := tilt_attains hg hc hp
  have he (d : Plane) : dot (q x) d = dot p d := by
    have hm : IsLocalMin (fun t : ℝ => tilt ψ p (x + t • d)) 0 := by
      filter_upwards with t
      simpa using hx (x+t • d)
    have ht : HasDerivAt (fun t : ℝ => dot p (x+t • d)) (dot p d) 0 := by
      simp_rw [show ∀ t : ℝ, dot p (x+t • d) = dot p x + t * dot p d by
        intro t; simp [dot]; ring]
      simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (dot p d)).const_add (dot p x))
    exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero ((hd x d).sub ht))
  refine ⟨x,plane_ext ?_ ?_⟩
  · simpa [dot] using he ![1,0]
  · simpa [dot] using he ![0,1]

def StrictSupport (ψ : Plane → ℝ) (q : Plane → Plane) : Prop :=
  ∀ x y, x ≠ y → dot (q x) (y-x) < ψ y - ψ x

theorem support_of_strict (hs : StrictConvexOn ℝ univ ψ) (hd : Directional ψ q) :
    StrictSupport ψ q := by
  intro x y hxy
  let d := y-x
  have hn : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hl : StrictConvexOn ℝ univ (fun t : ℝ => ψ (x+t • d)) := by
    refine ⟨convex_univ,?_⟩
    intro s _ t _ h a b ha hb hab
    have hne : x + s • d ≠ x + t • d := by
      intro e
      have h0 : (s-t) • d = 0 := by rw [sub_smul,add_left_cancel e,sub_self]
      exact h (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hn))
    have he : x + (a • s + b • t) • d = a • (x+s • d) + b • (x+t • d) := by
      rw [smul_add,smul_add,← mul_smul,← mul_smul,add_add_add_comm,← add_smul,hab,one_smul]
      simp [add_smul]
    dsimp only
    rw [he]
    exact hs.2 (mem_univ _) (mem_univ _) hne ha hb hab
  have hh := hl.lt_slope_of_hasDerivAt (mem_univ _) (mem_univ _) zero_lt_one (hd x d)
  simpa [slope_def_field,d] using hh

theorem gradient_inside (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hg : Growth K ψ) (hs : StrictSupport ψ q) : range q ⊆ interior K := by
  rintro _ ⟨x,rfl⟩
  by_contra hn
  obtain ⟨f,hf,hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point hK hn hi
  let d : Plane := ![f ![1,0], f ![0,1]]
  have repr (a : Plane) : f a = dot a d := by
    have e : a = a 0 • (![1,0] : Plane) + a 1 • (![0,1] : Plane) := by
      funext i; fin_cases i <;> simp
    calc
      f a = f (a 0 • (![1,0] : Plane) + a 1 • (![0,1] : Plane)) := congrArg f e
      _ = _ := by rw [map_add,map_smul,map_smul]; rfl
  have hd : d ≠ 0 := by
    intro e
    apply hf
    ext a
    simp [repr,e,dot]
  let u := x + d
  have hu : x ≠ u := by simpa [u,eq_comm] using hd
  have h1 := hs x u hu
  have h2 := hs u x hu.symm
  have hgap : dot (q x) d < dot (q u) d := by
    rw [show u-x=d by unfold u; abel] at h1
    rw [show x-u= -d by unfold u; abel, show dot (q u) (-d) = -dot (q u) d by simp [dot]; ring] at h2
    linarith
  obtain ⟨C,hC⟩ := hg.upper
  obtain ⟨t,ht,he⟩ : ∃ t : ℝ, 0 < t ∧ C - ψ u + dot (q u) u < t * (dot (q u) d - dot (q x) d) := by
    obtain ⟨t,ht⟩ := exists_gt (max 0 ((C - ψ u + dot (q u) u) / (dot (q u) d - dot (q x) d)))
    exact ⟨t,(le_max_left _ _).trans_lt ht,
      (div_lt_iff₀ (sub_pos.mpr hgap)).mp ((le_max_right _ _).trans_lt ht)⟩
  obtain ⟨a,ha,hea⟩ := hC (t • d)
  have hh := hmax a ha
  rw [repr,repr] at hh
  have hle : dot (q u) (t • d-u) ≤ ψ (t • d) - ψ u := by
    by_cases h : u = t • d
    · simp [h,dot]
    exact (hs _ _ h).le
  rw [show dot a (t • d) = t * dot a d by simp [dot]; ring] at hea
  rw [show dot (q u) (t • d-u) = t * dot (q u) d - dot (q u) u by simp [dot]; ring] at hle
  linarith [mul_le_mul_of_nonneg_left hh ht.le]

theorem gradient_range (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hg : Growth K ψ) (hc : Continuous ψ) (hd : Directional ψ q)
    (hs : StrictConvexOn ℝ univ ψ) : range q = interior K :=
  Subset.antisymm (gradient_inside hK hi hg (support_of_strict hs hd)) (interior_reached hg hc hd)


theorem strict_of_positive (c : SecondOrder ψ q H)
    (hp : ∀ s, ∀ a : Plane, a ≠ 0 → 0 < dot (step (H s) a) a)
    (hc : Continuous ψ) : StrictConvexOn ℝ univ ψ := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ h a b ha hb he
  let d := y-x
  have hn : d ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  let g : ℝ → ℝ := fun t => ψ (x + t • d)
  have dg : deriv g = fun t => dot (q (x+t • d)) d := by
    funext t
    have e : (fun u : ℝ => ψ (x + t • d + u • d)) = fun u : ℝ => g (t+u) := by
      funext u; simp [g,add_smul,add_assoc]
    have hd := (c.grad (x+t • d) d).deriv
    rw [e,deriv_comp_const_add,add_zero] at hd
    exact hd
  have hs : StrictConvexOn ℝ univ g := by
    apply strictConvexOn_univ_of_deriv2_pos (by unfold g; fun_prop)
    intro t
    have hd := c.hess (x+t • d) d
    have hh : HasDerivAt (fun u : ℝ => dot (q (x+t • d+u • d)) d)
        (dot (step (H (x+t • d)) d) d) 0 :=
      ((hd 0).mul_const (d 0)).add ((hd 1).mul_const (d 1))
    have e : (fun u : ℝ => dot (q (x+t • d+u • d)) d) =
        fun u : ℝ => deriv g (t+u) := by
      funext u; simp [dg,add_smul,add_assoc]
    have dd := hh.deriv
    rw [e,deriv_comp_const_add,add_zero] at dd
    change 0 < deriv (deriv g) t
    rw [dd]
    exact hp _ d hn
  have hh := hs.2 (mem_univ 0) (mem_univ 1) zero_ne_one ha hb he
  have el : x + b • d = a • x + b • y := by
    rw [show a = 1-b by linarith,sub_smul,one_smul]
    unfold d; rw [smul_sub]; abel
  simpa [g,el,show x+d=y by unfold d; abel] using hh

/-- The full prescribed gradient image is derived from growth. -/
def solutionOfGrowth (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hg : Growth K ψ) (hd : Differentiable ℝ ψ) (hq : Differentiable ℝ q)
    (c : SecondOrder ψ q H)
    (hp : ∀ s, ∀ a : Plane, a ≠ 0 → 0 < dot (step (H s) a) a)
    (he : ∀ s, (H s).det = Real.exp (-ψ s)) : Solution (interior K) where
  ψ := ψ
  q := q
  H := H
  differentiable := hd
  differentiable_q := hq
  second := c
  positive := hp
  equation := he
  target := gradient_range hK hi hg hd.continuous c.grad (strict_of_positive c hp hd.continuous)

#print axioms gradient_range
#print axioms strict_of_positive
#print axioms solutionOfGrowth
end PolarVolumes.Transverse
