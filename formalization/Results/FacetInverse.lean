import Results.FacetComparison

noncomputable section
namespace PolarVolumes.Gap.Trace
open Area Set Transverse Transverse.Input Filter Topology
variable {K : Set Plane} (U V : Barrier K) {f g : Plane → ℝ} {B R : ℝ}

theorem factor_pos (A : Primal K f U.q) (G : Primal K g V.q) (h : Estimate f g B R) :
    0 < R*B := by
  have he : e 0 ≠ 0 := by simp [e]
  have hp := ((h.2 0).2.1 (e 0)).2
  rw [primal_Q A, primal_Q G] at hp
  exact pos_of_mul_pos_left ((A.positive 0 _ he).trans_le hp) (G.positive 0 _ he).le

theorem inverse_action (x d : Plane) :
    fderiv ℝ U.q x (fderiv ℝ U.g (U.q x) d) = d := by
  obtain ⟨e,he⟩ := U.equivalence x
  rw [(U.inverse_derivative x e he).fderiv, ← he]
  exact e.symm_apply_apply d

theorem scaled_inverse (A : Primal K f U.q) (G : Primal K g V.q)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x d : Plane)
    (h : ∀ y, a * Q g x y ≤ b * Q f x y) :
    a * dot (fderiv ℝ U.g (U.q x) d) d ≤ b * dot (fderiv ℝ V.g (V.q x) d) d := by
  let u := fderiv ℝ U.g (U.q x) d
  let v := fderiv ℝ V.g (V.q x) d
  let L := fderiv ℝ V.q x
  have hu : fderiv ℝ U.q x u = d := inverse_action U x d
  have hv : L v = d := inverse_action V x d
  have gs : ∀ᶠ t in 𝓝 x, HasFDerivAt g ((cotL ∘ V.q) t) t :=
    Eventually.of_forall G.grad
  have sym : dot (L u) v = dot (L v) u :=
    second_derivative_symmetric_of_eventually_of_real gs
      (cotL.hasFDerivAt.comp x (G.jac x).hasFDerivAt) u v
  rw [hv] at sym
  have h0 (w : Plane) : 0 ≤ dot (L w) w := by
    by_cases hw : w = 0
    · simp [hw,dot]
    exact (G.positive x w hw).le
  have hs : 0 ≤ a^2 * dot (L u) u - 2*a*b * dot d u + b^2 * dot d v := by
    have hh := h0 (a • u - b • v)
    rw [map_sub,map_smul,map_smul,hv] at hh
    simp only [dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hh sym ⊢
    linarith only [hh,congrArg (fun t : ℝ => a*b*t) sym]
  have hu' := h u
  rw [primal_Q A,primal_Q G,hu] at hu'
  change a * dot (L u) u ≤ b * dot d u at hu'
  change a * dot u d ≤ b * dot v d
  rw [show dot u d = dot d u by simp [dot,mul_comm],
      show dot v d = dot d v by simp [dot,mul_comm]]
  apply le_of_mul_le_mul_left _ hb
  linarith only [hs,mul_le_mul_of_nonneg_left hu' ha.le]

theorem inverse_comparison (A : Primal K f U.q) (G : Primal K g V.q)
    (h : Estimate f g B R) (x d : Plane) :
    (1/B)*dot (fderiv ℝ U.g (U.q x) d) d ≤ dot (fderiv ℝ V.g (V.q x) d) d ∧
    dot (fderiv ℝ V.g (V.q x) d) d ≤ R*B*dot (fderiv ℝ U.g (U.q x) d) d := by
  constructor
  · simpa only [one_mul] using scaled_inverse U V A G (one_div_pos.mpr h.1)
      zero_lt_one x d (fun y => by rw [one_mul]; exact ((h.2 x).2.1 y).1)
  · simpa only [one_mul] using scaled_inverse V U G A zero_lt_one (factor_pos U V A G h)
      x d (fun y => by rw [one_mul]; exact ((h.2 x).2.1 y).2)

#print axioms factor_pos
#print axioms inverse_action
#print axioms scaled_inverse
#print axioms inverse_comparison
end PolarVolumes.Gap.Trace