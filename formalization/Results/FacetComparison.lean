import Results.FacetSupport

noncomputable section
namespace PolarVolumes.Gap.Trace
open Area Set Transverse Transverse.Input
open PentagonToric (Vec)
variable {K : Set Plane} {f g : Plane → ℝ} {p q : Plane → Plane} {a b c B R : ℝ}

/-- Compare deficits from any supporting hyperplane, using only the Primal
growth conditions and nonnegativity of the difference of Hessians. -/
theorem support_comparison (A : Primal K f q) (G : Primal K g p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ x d, b*Q g x d ≤ a*Q f x d)
    (d : Plane) (hs : ∀ y ∈ K, dot y d ≤ c) (he : ∃ y ∈ K, dot y d = c) (x : Plane) :
    b*(c-dot (p x) d) ≤ a*(c-dot (q x) d) := by
  obtain ⟨w,hw,hw'⟩ := he
  obtain ⟨M,hM⟩ := A.growth.upper
  obtain ⟨L,hL⟩ := A.growth.lower
  obtain ⟨N,hN⟩ := G.growth.lower
  by_contra! hlt
  let δ := b*(c-dot (p x) d) - a*(c-dot (q x) d)
  have hδ : 0 < δ := sub_pos.mpr hlt
  let C := a*(L+M)+b*(N+g x-dot w x)
  obtain ⟨t,ht⟩ := exists_gt (max 0 (C/δ))
  have ht' : 0 < t := (le_max_left _ _).trans_lt ht
  have hc := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt ht)
  obtain ⟨u,hu,hu'⟩ := hM (x + t • d)
  rw [dot_add,dot_smul] at hu'
  have hu'' : f (x+t • d) ≤ f x + L + t*c + M := by
    linarith only [hu',hL x u hu, mul_le_mul_of_nonneg_left (hs u hu) ht'.le]
  have hw'' := hN (x+t • d) w hw
  rw [dot_add,dot_smul,hw'] at hw''
  unfold C δ at hc
  linarith only [hc,ray_support A G h x d ht',
    mul_le_mul_of_nonneg_left hu'' ha,mul_le_mul_of_nonneg_left hw'' hb]

theorem support_bounds (A : Primal K f q) (G : Primal K g p)
    (h : Estimate f g B R)
    (d : Plane) (hs : ∀ y ∈ K, dot y d ≤ c) (he : ∃ y ∈ K, dot y d = c) (x : Plane) :
    (1/B)*(c-dot (p x) d) ≤ c-dot (q x) d ∧
    c-dot (q x) d ≤ R*B*(c-dot (p x) d) := by
  have hpos (u : Plane) (hu : u ≠ 0) : 0 < Q f x u ∧ 0 < Q g x u := by
    rw [primal_Q A,primal_Q G]
    exact ⟨A.positive x u hu,G.positive x u hu⟩
  have hp := hpos (e 0) (by simp [e])
  have hR := pos_of_mul_pos_left (hp.1.trans_le ((h.2 x).2.1 (e 0)).2) hp.2.le
  constructor
  · simpa only [one_mul] using support_comparison A G zero_le_one
      (one_div_pos.mpr h.1).le (fun y u => by rw [one_mul]; exact ((h.2 y).2.1 u).1) d hs he x
  · simpa only [one_mul] using support_comparison G A hR.le zero_le_one
      (fun y u => by rw [one_mul]; exact ((h.2 y).2.1 u).2) d hs he x

variable {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → Vec) (F : Fan ι) (z : Plane)
  (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)

include hv in
theorem facet_support (hz : z ∈ interior F.body) (i : ι) :
    (∀ y ∈ body v z, dot y (z - F.p i) ≤ 1/3) ∧
    ∃ y ∈ body v z, dot y (z - F.p i) = 1/3 := by
  have hs := (F.interior_iff z).mp hz i
  have hu (j : ι) : dot (F.p j - z) (F.normal i z) ≤ 1 := by
    rw [Fan.normal,dot_smul,Fan.dot_sub,inv_mul_le_iff₀ hs,mul_one,Fan.slack]
    linarith only [F.support i j]
  have he : dot (F.p i - z) (F.normal i z) = 1 := by
    rw [Fan.normal,dot_smul,Fan.dot_sub,← Fan.slack, inv_mul_cancel₀ hs.ne']
  have hd (y : Plane) : dot y (z - F.p i) = dot (F.p i - z) (-y) := by
    simp [dot]
    ring
  rw [description F v hv z]
  refine ⟨fun y hy => (hd y).trans_le (hy i),-(1/3:ℝ) • F.normal i z,?_,?_⟩
  · intro j
    rw [neg_smul,neg_neg,dot_smul]
    linarith only [hu j]
  · rw [hd,neg_smul,neg_neg,dot_smul,he,mul_one]

include hv in
theorem facet_comparison (hz : z ∈ interior F.body) (A : Primal (body v z) f q)
    (G : Primal (body v z) g p) (h : Estimate f g B R) (x : Plane) (i : ι) :
    (1/B) * Residual.labels v z (p x) i ≤ Residual.labels v z (q x) i ∧
    Residual.labels v z (q x) i ≤ R * B * Residual.labels v z (p x) i := by
  have he (y : Plane) : Residual.labels v z y i = 1/3 - dot y (z-F.p i) := by
    rw [Residual.labels,hv]
    simp [lift,dot]
    ring
  obtain ⟨hs,ha⟩ := facet_support v F z hv hz i
  rw [he,he]
  exact support_bounds A G h _ hs ha x

#print axioms support_comparison
#print axioms support_bounds
#print axioms facet_support
#print axioms facet_comparison
end PolarVolumes.Gap.Trace