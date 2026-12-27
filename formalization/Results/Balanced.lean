import Results.MonomialWeights

noncomputable section
namespace PolarVolumes.Moment
open Toric Reduction Reduction.Patch
open PentagonToric (Vec det)
open scoped Classical
variable {ι : Type} [Fintype ι] {v : ι → Vec}

def logGap (x y : ι → ℂ) (k : ι) := Real.log ‖x k‖ - Real.log ‖y k‖
def argGap (x y : ι → ℂ) : Phase ι := fun k => angle (x k) - angle (y k)

theorem weights (x y : ι → ℂ) (q r : Vec)
    (h : weight v x (cross q r) = weight v y (cross q r)) :
    (∑ k, (det (v k) q r : ℝ) * logGap x y k) = 0 ∧
      lin q r (β v (argGap x y)) = 0 := by
  have h0 := sub_eq_zero.mpr h
  unfold weight at h0
  rw [← Finset.sum_sub_distrib] at h0
  have he (k : ι) : ev (v k) (cross q r) = det (v k) q r :=
    (ev_cross q r _).trans (cyclic_det (v k) q r).symm
  simp_rw [← smul_sub,he] at h0
  constructor
  · have hh := congrArg Prod.fst h0
    simpa [logPhase,logGap,Prod.fst_sum] using hh
  · have hh := congrArg Prod.snd h0
    have e : β v (argGap x y) = ∑ k, axis (v k) (argGap x y k) := by
      funext j
      fin_cases j <;> simp [β,rays,Finset.sum_apply,axis]
    rw [e,map_sum]
    simp_rw [lin_axis]
    simpa [argGap,logPhase,Prod.snd_sum] using hh

omit [Fintype ι] in
theorem gap_nonneg (x y : ι → ℂ) (k : ι) (h : x k = 0 ↔ y k = 0) :
    0 ≤ (squared x k - squared y k) * logGap x y k ∧
    ((squared x k - squared y k) * logGap x y k = 0 → ‖x k‖ = ‖y k‖) := by
  by_cases hx : x k = 0
  · simp [squared,hx,h.mp hx]
  have hy := not_iff_not.mpr h |>.mp hx
  have hx' := norm_pos_iff.mpr hx
  have hy' := norm_pos_iff.mpr hy
  rcases lt_trichotomy ‖x k‖ ‖y k‖ with hl|he|hr
  · have hp : 0 < (squared x k - squared y k) * logGap x y k := by
      apply mul_pos_of_neg_of_neg
      · unfold squared; nlinarith
      · exact sub_neg.mpr (Real.log_lt_log hx' hl)
    exact ⟨hp.le,fun hz => (hp.ne' hz).elim⟩
  · simp [squared,he]
  · have hp : 0 < (squared x k - squared y k) * logGap x y k := by
      apply mul_pos
      · unfold squared; nlinarith
      · exact sub_pos.mpr (Real.log_lt_log hy' hr)
    exact ⟨hp.le,fun hz => (hp.ne' hz).elim⟩

variable (p : Patch v)
def admissiblePatch (k : ι) := 0 < det (v k) (v p.i) (v p.j)

theorem at_edge (hc : ∀ k, k ≠ p.i → k ≠ p.j → admissiblePatch p k)
    (x y : ι → ℂ) (hx : ∀ k, k ≠ p.i → k ≠ p.j → x k ≠ 0) (h : mono v x = mono v y)
    (m : Vec) (hi : 0 ≤ ev (v p.i) m) (hj : 0 ≤ ev (v p.j) m)
    (fi : x p.i = 0 → ev (v p.i) m = 0) (fj : x p.j = 0 → ev (v p.j) m = 0) :
    (∀ k, y k = 0 → ev (v k) (cross (v p.i) (v p.j)) = 0 ∧ ev (v k) m = 0) ∧
    weight v x m = weight v y m := by
  have hh (k : ι) (hk : k ≠ p.i) (hl : k ≠ p.j) :
      0 < ev (v k) (cross (v p.i) (v p.j)) := by
    rw [ev_cross,← cyclic_det (v k)]
    exact hc k hk hl
  apply test v x y h
  · intro k
    by_cases hk : k = p.i
    · rw [hk,ev_left]
    by_cases hl : k = p.j
    · rw [hl,ev_right]
    exact (hh k hk hl).le
  · intro k h0
    by_cases hk : k = p.i
    · exact hk.symm ▸ hi
    by_cases hl : k = p.j
    · exact hl.symm ▸ hj
    exact ((hh k hk hl).ne' h0).elim
  · intro k h0
    by_cases hk : k = p.i
    · subst k; exact ⟨ev_left _ _,fi h0⟩
    by_cases hl : k = p.j
    · subst k; exact ⟨ev_right _ _,fj h0⟩
    exact (hx k hk hl h0).elim

theorem on_patch (hc : ∀ k, k ≠ p.i → k ≠ p.j → admissiblePatch p k)
    (x y : ι → ℂ) (hx : ∀ k, k ≠ p.i → k ≠ p.j → x k ≠ 0) (h : mono v x = mono v y) :
    (∀ k, x k ≠ 0 → y k ≠ 0) ∧
    weight v x (cross (v p.i) (v p.j)) = weight v y (cross (v p.i) (v p.j)) ∧
    (x p.i ≠ 0 → weight v x (cross (v p.j) p.w) = weight v y (cross (v p.j) p.w)) ∧
    (x p.j ≠ 0 → weight v x (cross p.w (v p.i)) = weight v y (cross p.w (v p.i))) := by
  have ec := at_edge p hc x y hx h (cross (v p.i) (v p.j)) (by rw [ev_left]) (by rw [ev_right])
    (fun _ => ev_left _ _) (fun _ => ev_right _ _)
  have ei : ev (v p.i) (cross (v p.j) p.w) = 1 := by
    rw [ev_cross,← cyclic_det (v p.i),p.basis]
  have ej : ev (v p.j) (cross p.w (v p.i)) = 1 := by
    rw [ev_cross,cyclic_det,p.basis]
  have ea (hn : x p.i ≠ 0) := at_edge p hc x y hx h (cross (v p.j) p.w)
    (by rw [ei]; norm_num) (by rw [ev_left]) (fun hh => (hn hh).elim) (fun _ => ev_left _ _)
  have eb (hn : x p.j ≠ 0) := at_edge p hc x y hx h (cross p.w (v p.i))
    (by rw [ev_right]) (by rw [ej]; norm_num) (fun _ => ev_right _ _) (fun hh => (hn hh).elim)
  refine ⟨?_,ec.2,fun hn => (ea hn).2,fun hn => (eb hn).2⟩
  intro k hk hy
  by_cases hi : k = p.i
  · subst k
    exact one_ne_zero (ei.symm.trans ((ea hk).1 _ hy).2)
  by_cases hj : k = p.j
  · subst k
    exact one_ne_zero (ej.symm.trans ((eb hk).1 _ hy).2)
  have hz := (ec.1 k hy).1
  rw [ev_cross,← cyclic_det (v k)] at hz
  exact (show 0 < det (v k) _ _ from hc k hi hj).ne' hz


def orth (x y : ι → ℂ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun r := ∑ k, r k * logGap x y k
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.mul_sum,mul_assoc]

theorem gap_zero (x y : ι → ℂ) (h : ∀ k, x k = 0 ↔ y k = 0)
    (hr : squared x - squared y ∈ rowSpace v)
    (ha : x p.i ≠ 0 → orth x y p.A = 0)
    (hb : x p.j ≠ 0 → orth x y p.B = 0)
    (hc : orth x y p.C = 0) :
    ∀ k, ‖x k‖ = ‖y k‖ := by
  let r := squared x - squared y
  have h1 : r p.i * orth x y p.A = 0 := by
    by_cases e : x p.i = 0
    · simp [r,squared,e,(h _).mp e]
    rw [ha e,mul_zero]
  have h2 : r p.j * orth x y p.B = 0 := by
    by_cases e : x p.j = 0
    · simp [r,squared,e,(h _).mp e]
    rw [hb e,mul_zero]
  have hz : orth x y r = 0 := by
    have he := congrArg (orth x y) (p.lift_unique r hr)
    rw [← he]
    simp only [lift,twoplane,map_add,map_smul,smul_eq_mul,h1,h2,hc,mul_zero,zero_add]
  change ∑ k, (squared x k - squared y k)*logGap x y k = 0 at hz
  intro k
  exact (gap_nonneg x y k (h k)).2
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (gap_nonneg x y i (h i)).1)).mp hz k
      (Finset.mem_univ k))

theorem same_orbit (x y : coneShell v) (he : ∀ k, ‖x.val k‖ = ‖y.val k‖)
    (ha : x.val p.i ≠ 0 → p.L (β v (argGap x.val y.val)) = 0)
    (hb : x.val p.j ≠ 0 → p.M (β v (argGap x.val y.val)) = 0)
    (hc : p.N (β v (argGap x.val y.val)) = 0) :
    coneProjection v x = coneProjection v y := by
  let a := argGap x.val y.val
  let t := β v a
  let b := a - onlyAt p.i (p.L t) - onlyAt p.j (p.M t)
  have hk : b ∈ (β v).ker := by
    rw [AddMonoidHom.mem_ker]
    unfold b
    rw [map_sub,map_sub,beta_only,beta_only]
    have hh : p.N t = 0 := hc
    have ed := p.decomp t
    rw [hh,show axis p.w 0 = 0 by funext k; fin_cases k <;> simp [axis],add_zero] at ed
    change t - _ - _ = _
    exact sub_eq_zero.mpr (sub_eq_iff_eq_add.mpr ((add_comm _ _).trans ed).symm)
  apply (projection_fibres v x y).mpr
  refine ⟨⟨b,hk⟩,fun k => ?_⟩
  by_cases h : x.val k = 0
  · have h' : y.val k = 0 := norm_eq_zero.mp ((he k).symm.trans (by simp [h]))
    simp [h,h']
  have hi : onlyAt p.i (p.L t) k = 0 := by
    by_cases e : p.i = k
    · subst k
      simp [onlyAt,t,a,ha h]
    simp [onlyAt,e]
  have hj : onlyAt p.j (p.M t) k = 0 := by
    by_cases e : p.j = k
    · subst k
      simp [onlyAt,t,a,hb h]
    simp [onlyAt,e]
  change exp (b k) * y.val k = x.val k
  rw [show b k = a k by simp [b,hi,hj]]
  calc
    _ = exp (a k) * ((‖y.val k‖ : ℂ) * exp (angle (y.val k))) := by rw [phase_eq]
    _ = (‖x.val k‖ : ℂ) * exp (angle (x.val k)) := by
      rw [mul_left_comm,← exp_add,he]
      simp [a,argGap]
    _ = _ := phase_eq _

theorem unique_in_patch (hc : ∀ k, k ≠ p.i → k ≠ p.j → admissiblePatch p k)
    (x y : coneShell v) (hx : ∀ k, k ≠ p.i → k ≠ p.j → x.val k ≠ 0)
    (h : mono v x.val = mono v y.val) : coneProjection v x = coneProjection v y := by
  obtain ⟨hxy,hn,hl,hm⟩ := on_patch p hc _ _ hx h
  have hyx := (on_patch p hc _ _ (fun k a b => hxy k (hx k a b)) h.symm).1
  have he (k : ι) : x.val k = 0 ↔ y.val k = 0 :=
    not_iff_not.mp ⟨hxy k,hyx k⟩
  have a := fun hi => weights _ _ _ _ (hl hi)
  have b := fun hj => weights _ _ _ _ (hm hj)
  have c := weights _ _ _ _ hn
  apply same_orbit p x y _ (fun hi => (a hi).2) (fun hj => (b hj).2) c.2
  refine gap_zero p x.val y.val he ((rowSpace v).sub_mem x.property.1 y.property.1)
    (fun hi => (a hi).1) ?_ c.1
  intro hj
  have hb := (b hj).1
  have eb (k : ι) : p.B k = (det (v k) p.w (v p.i) : ℝ) := by
    unfold B det
    push_cast
    ring
  simpa only [orth,LinearMap.coe_mk,AddHom.coe_mk,eb] using hb


def ValidAtlas (v : ι → Vec) : Prop :=
  ∀ x : coneShell v, ∃ p : Patch v,
    (∀ k, k ≠ p.i → k ≠ p.j → admissiblePatch p k) ∧
    (∀ k, k ≠ p.i → k ≠ p.j → x.val k ≠ 0)

theorem atlas_of_supports [DecidableEq ι] (next : ι → ι) (hg : GoodCone.good v next)
    (ps : ι → Patch v) (h₁ : ∀ k, (ps k).i = k) (h₂ : ∀ k, (ps k).j = next k)
    (hs : ∀ i j, if j = i ∨ j = next i then det (v i) (v (next i)) (v j) = 0
      else 0 < det (v i) (v (next i)) (v j)) : ValidAtlas v := by
  intro x
  obtain ⟨i,hi⟩ := shell_support v next hg (Reduction.normalize v x)
  refine ⟨ps i,?_,?_⟩
  · intro k h l
    rw [h₁] at h
    rw [h₂] at l
    have he := hs i k
    rw [ite_eq_right (not_or.mpr ⟨h,l⟩)] at he
    unfold admissiblePatch
    rw [h₁,h₂,cyclic_det]
    exact he
  · intro k h l hx
    rw [h₁] at h
    rw [h₂] at l
    exact (hi k (by simp [Reduction.normalize,stretch,hx])).elim h l

theorem atlasP : ValidAtlas PentagonToric.ray :=
  atlas_of_supports _ GoodCone.Pentagon.all_faces Patch.Pentagon.canon (fun _ => rfl)
    (fun _ => rfl) PentagonToric.supports

theorem atlasH : ValidAtlas HexagonToric.ray :=
  atlas_of_supports _ GoodCone.Hexagon.all_faces Patch.Hexagon.canon (fun _ => rfl)
    (fun _ => rfl) HexagonToric.supports

theorem has_nonzero (hv : ValidAtlas v) (x : coneShell v) :
    ∃ a : lattice v, a ≠ 0 ∧ mono v x.val a ≠ 0 := by
  obtain ⟨p,hc,hx⟩ := hv x
  let c := cross (v p.i) (v p.j)
  have hv' (k : ι) : 0 ≤ ev (v k) c := by
    by_cases hi : k = p.i
    · unfold c; rw [hi,ev_left]
    by_cases hj : k = p.j
    · unfold c; rw [hj,ev_right]
    unfold c
    rw [ev_cross,← cyclic_det (v k)]
    exact (show 0 < det (v k) _ _ from hc _ hi hj).le
  let a : lattice v := ⟨c,hv'⟩
  refine ⟨a,?_,(mono_ne v _ a).mpr ?_⟩
  · intro he
    have e : ev p.w c = 1 := (ev_cross _ _ _).trans p.basis
    rw [show c = 0 from congrArg Subtype.val he] at e
    simp [ev] at e
  · intro k hk
    by_cases hi : k = p.i
    · rw [hi]; exact ev_left _ _
    by_cases hj : k = p.j
    · rw [hj]; exact ev_right _ _
    exact (hx k hi hj hk).elim

theorem has_degree (i j k : ι) (hd : det (v i) (v j) (v k) = 1)
    (a : lattice v) (ha : a ≠ 0) : ∃ l, 0 < ev (v l) a.val := by
  by_contra! h
  have hz (l : ι) := le_antisymm (h l) (a.property l)
  apply ha
  apply Subtype.ext
  rw [← reconstruct _ _ _ hd a.val,hz,hz,hz]
  simp [expand]

theorem cone_injective (hv : ValidAtlas v) (x y : coneShell v)
    (h : mono v x.val = mono v y.val) : coneProjection v x = coneProjection v y := by
  obtain ⟨p,hc,hx⟩ := hv x
  exact unique_in_patch p hc x y hx h

end PolarVolumes.Moment
