import Sharp.Maximum

/-! Strictly tall members of the extremal family, still in the fixed progression. -/
noncomputable section
namespace Toric
open Sharp Sharp.Chain RoundTwo.Gen RoundTwo PolarVolumes.Area Filter

/-- The three anchors are excluded. Every moving vertex is strictly above
the line of slope T through (1,0) and strictly to the right of that anchor. -/
def Tall {k : ℕ} (T : ℕ) (p : Fin (k+3) → ℤ × ℤ) : Prop :=
  ∀ i, 2 < i.val → 1 < (p i).1 ∧ (T : ℤ) * ((p i).1 - 1) < (p i).2

theorem tall_ray {k : ℕ} (T : ℕ) (p : Index k → ℤ × ℤ)
    (hx : ∀ i, 2 < i.val → 1 < (p i).1) (a : ℤ) (ha : 0 < a) :
    ∀ᶠ L : ℤ in atTop, Tall T (bend (a*L) ∘ p) := by
  unfold Tall
  refine eventually_all.2 fun i => ?_
  by_cases hi : 2 < i.val
  · have h := hx i hi
    have hp : 0 < a * ((p i).1 * ((p i).1 - 1)) :=
      mul_pos ha (mul_pos (by omega) (by omega))
    filter_upwards [eventually_gt_atTop (0 : ℤ),
      eventually_gt_atTop ((T : ℤ) * ((p i).1 - 1) - (p i).2)] with L hL hT
    intro _
    refine ⟨h, ?_⟩
    change (T : ℤ) * ((p i).1 - 1) < (p i).2 + a * L * ((p i).1 * ((p i).1 - 1))
    rw [mul_right_comm a L]
    have hm := mul_le_mul_of_nonneg_right
      (show 1 ≤ a * ((p i).1 * ((p i).1 - 1)) by omega) hL.le
    linarith only [hT, hm]
  exact Eventually.of_forall fun _ h => (hi h).elim

/-- Choose the bend before any affine completion, for arbitrary residues. -/
theorem tall_construct (k T a : ℕ) (ha : 1 ≤ a) (b : Param k ℤ) :
    ∃ s : Param k ℤ, Class a b s ∧ prodX s ≠ 0 ∧ Increasing s ∧
      Strict (point s) ∧ Tall T (point s) := by
  let p := horizontal a b
  have hD : prodX p ≠ 0 := product_ne a ha b
  have hA : 0 < (a : ℤ) * (prodX p)^2 :=
    mul_pos (by omega) (sq_pos_of_ne_zero hD)
  have hs := strict_ray (point p)
    (fun i h => by simp [point,xx,h])
    (fun i h => by simp [point,xx,h])
    (horiz_inc a ha b) (horiz_pos a ha b) _ hA
  have ht := tall_ray T (point p) (horizontal_gt a ha b) _ hA
  obtain ⟨L,hL,hT⟩ := (hs.and ht).exists
  refine ⟨liftRay a p L,fun i => (liftRay_class a p L i).trans (horizontal_class a b i),
    ?_, ?_, ?_, ?_⟩
  · rwa [liftRay_prod]
  · intro i j hi hij
    rw [liftRay_x,liftRay_x]
    exact horiz_inc a ha b i j hi hij
  · rwa [liftRay_point]
  · rwa [liftRay_point]

/-- The affine completion changes neither the original labels nor the height test. -/
theorem tall_chamber (k T a : ℕ) (ha : 1 ≤ a) (b : Param k ℤ) :
    ∃ s : Param k ℤ, Class a b s ∧ Chamber s ∧ Tall T (point s) := by
  obtain ⟨s,hc,hD,hx,hs,hT⟩ := tall_construct k T a ha b
  obtain ⟨L,hdet,hh⟩ := ((Shift.along_det a ha s).and (Shift.along_height a ha s hs)).exists
  let t := Shift.along s (a*L)
  have ht : Strict (point t) := by unfold t; rwa [Shift.along_point]
  have hdt : prodX t ≠ 0 := by unfold t; rwa [Shift.along_prod]
  have hm := Shift.moved_strict t ht hdet
  have hr : Sharp.Regular (asQ t) := Frame.regular_map (Int.castRingHom ℚ)
    (by exact Int.cast_injective)
    ⟨hdt,hdet.ne',fun i => (hh i).ne',fun i => (hm i _ (twoStep i) (Cyclic.rotate_ne k _)).ne'⟩
  have hq := Frame.regular_lines hr
  refine ⟨t,fun i => (Shift.along_class a s L i).trans (hc i),
    ⟨?_,hdt,ht,hdet,hm,hh,hr,Frame.vertices_rows _ hq.1 hq.2,
      Sharp.realize hm hh,image_eq t⟩,?_⟩
  · intro i j hi hij
    unfold t
    rw [Shift.along_x,Shift.along_x]
    exact hx i j hi hij
  · unfold t
    rwa [Shift.along_point]

/-- The witness is on the original polygon with the prescribed slopes. -/
theorem tall_minimizer (k T : ℕ) (hk : 1 ≤ k) :
    ∃ (s : Sharp.Param k ℤ) (z : Plane), Sharp.Strict (Sharp.point s) ∧
      Sharp.Witness (k+3) (Sharp.hull (Sharp.point s)) z ∧ Tall T (Sharp.point s) := by
  obtain ⟨_,_,_,_,_,_,_,h,a,ρ,H⟩ := progression k hk
  obtain ⟨s,hc,hs,hT⟩ := tall_chamber k T a H.positive ρ
  obtain ⟨_,z,hw⟩ := Sharp.identify hs h.original ((H.every s hc).good hs.realFan.strict)
  exact ⟨s,z,hs.strict,hw.original,hT⟩

end Toric
