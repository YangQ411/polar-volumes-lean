import Results.CanonicalGlue

noncomputable section
namespace PolarVolumes.Analytic.Patch
open Set Moment ConeHessian Area Transverse Levi
open PentagonToric (Vec)
open scoped Classical ContDiff Topology ComplexOrder
variable {ι : Type} [Fintype ι] {v : ι → Vec}

theorem uniformize_add (w u : W) : uniformize (w+u) = uniformize u * uniformize w := by
  funext i
  simp [uniformize,add_div,Complex.exp_add,mul_comm]

theorem character_shift (P : Patch v) (w u : W) (a : Toric.lattice v) :
    (act (uniformize u) (uniformize_torus u) (P.write (P.expo w))).val a =
      χ (uniformize (w+u)) a.val := by
  change χ (uniformize u) a.val * (P.write _).val a = _
  rw [P.expo_character,uniformize_add,χ_mul]

theorem torus_scaling {f : Space → ℝ} (Φ : target v → ℝ)
    (cov : Covering v)
    (hs : ∀ P : Patch v, ∀ z ∈ cylinder, ContinuousAt (Φ ∘ P.write) z)
    (he : ∀ w : W, ∀ y : target v, (∀ a, y.val a = χ (uniformize w) a.val) →
      Φ y = f (logReal w))
    (u : W) (r : ℝ) (hf : ∀ x : Space, f (x + logReal u) = r * f x)
    (x : target v) :
    Φ (act (uniformize u) (uniformize_torus u) x) = r * Φ x := by
  let Y := fun y : target v => Φ (act (uniformize u) (uniformize_torus u) y)
  let Z := fun y : target v => r * Φ y
  suffices h : Y = Z from congrFun h x
  apply unique_extension cov
  · intro P z hz
    have ht := uniformize_torus u
    have h : ContinuousAt (P.diagonal (uniformize u)) z := (P.linearAction _).continuous.continuousAt
    apply ((hs P _ (P.diagonal_cylinder ht hz)).comp h).congr
    filter_upwards [open_cylinder.eventually_mem hz] with y hy
    simp only [Y,Function.comp_apply,P.write_diagonal ht hy]
  · intro P z hz
    exact continuousAt_const.mul (hs P z hz)
  intro P w
  unfold Y Z
  rw [he (w+u) _ (P.character_shift w u),he w _ (P.expo_character w)]
  have e : logReal (w+u) = logReal w + logReal u := by ext i; simp [logReal]
  rw [e,hf]

theorem compact_lift (t : Reduction.T) :
    ∃ u : W, uniformize u = compact t ∧ logReal u = 0 := by
  obtain ⟨u,hu⟩ := uniformize_surj (compact_torus t)
  refine ⟨u,hu,?_⟩
  funext i
  have h := congrArg norm (congrFun hu i)
  simp [compact,uniformize,Complex.norm_exp,Complex.div_ofNat_re] at h
  exact h

def radialLog (b : Plane) (s : ℝ) : W := fun i => ((2*s*Comparison.direction b i : ℝ) : ℂ)

def radial (b : Plane) (s : ℝ) (x : target v) : target v :=
  act (uniformize (radialLog b s)) (uniformize_torus _) x

theorem radial_formula (b : Plane) (s : ℝ) (i : Fin 3) :
    uniformize (radialLog b s) i = (Real.exp (s*Comparison.direction b i) : ℂ) := by
  rw [uniformize,radialLog,Complex.ofReal_exp]
  push_cast
  congr 1
  ring
theorem scaling_transfer {U : Set Plane} (S : Solution U) (b : Plane)
    (cov : Covering v) (h : ∀ P : Patch v, P.LocalPotential (cone b S.potential)) :
    ∃ Φ : target v → ℝ, (∀ t : Reduction.T, ∀ x, Φ (twist t x) = Φ x) ∧
      (∀ s : ℝ, ∀ x, Φ (radial b s x) = Real.exp (2*s) * Φ x) ∧
      (∀ w : W, ∀ y : target v,
      (∀ a, y.val a = χ (uniformize w) a.val) →
        Φ y = cone b S.potential (logReal w)) ∧
      ∀ P : Patch v, ∀ z ∈ cylinder, let F := Φ ∘ P.write
        ContDiffAt ℝ ∞ F z ∧
        extDeriv (normalizedOmega F) z = 0 ∧
        (∀ u v, normalizedOmega F z ![u,Complex.I • v] = normalizedMetric F z u v) ∧
        (∀ u : W, u ≠ 0 → 0 < normalizedMetric F z u u ∧
          0 < normalizedOmega F z ![u,Complex.I • u]) ∧
        density F z = 1 ∧ (matrix F z).PosDef ∧ ∀ u v, ricci F z u v = 0 := by
  obtain ⟨Φ,he,hs⟩ := glue_transfer S b cov h
  have hc (P : Patch v) (z : W) (hz : z ∈ cylinder) : ContinuousAt (Φ ∘ P.write) z :=
    (hs P z hz).1.continuousAt
  refine ⟨Φ,?_,?_,he,hs⟩
  · intro t x
    obtain ⟨u,hu,hu'⟩ := compact_lift t
    have e := torus_scaling Φ cov hc he u 1 (by intro y;rw [hu',add_zero,one_mul]) x
    have hact : act (uniformize u) (uniformize_torus u) x = twist t x := by
      rw [← compact_act]
      congr
    rw [hact,one_mul] at e
    exact e
  intro s x
  apply torus_scaling Φ cov hc he (radialLog b s) _ _ x
  intro y
  have hr : logReal (radialLog b s) = (2*s) • Comparison.direction b := by
    ext i
    simp [logReal,radialLog]
  rw [hr,homogeneous]

end PolarVolumes.Analytic.Patch
