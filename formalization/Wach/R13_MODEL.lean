import Wach.Hull
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Base change and positivity. -/

noncomputable section
namespace Wach
variable {K L : Type*} [CommRing K] [CommRing L] {n : ℕ} [NeZero n]

def mapPt (f : K →+* L) (x : Pt K) : Pt L := (f x.1, f x.2)

namespace Frame
variable (P : Frame K n) (f : K →+* L)

omit [NeZero n] in
theorem map_slack (x : Pt K) (i : Fin n) :
    (P.map f).slack (mapPt f x) i = f (P.slack x i) := by
  simp [slack, map, mapPt, dot]

theorem map_incident (h : P.Incident) : (P.map f).Incident := by
  intro i
  change (P.map f).slack (mapPt f (P.v i)) i = 0 ∧ (P.map f).slack (mapPt f (P.v i)) (i+1) = 0
  rw [P.map_slack, P.map_slack, (h i).1, (h i).2, map_zero]
  exact ⟨rfl, rfl⟩

theorem map_k (i : Fin n) : (P.map f).k i = f (P.k i) := by
  simp [map, k, det]

omit [NeZero n] in
theorem map_D (x : Pt K) : (P.map f).D (mapPt f x) = f (P.D x) := by
  simp [D, P.map_slack]

theorem map_Ai (x : Pt K) (i : Fin n) :
    (P.map f).Ai (mapPt f x) i = f (P.Ai x i) := by
  simp [Ai, P.map_k, P.map_slack]

theorem map_A (x : Pt K) : (P.map f).A (mapPt f x) = f (P.A x) := by
  simp [A, P.map_Ai]

end Frame

namespace Frame
variable {F E : Type*} [Field F] [Field E] (P : Frame F n)

theorem map_prob (f : F →+* E) (x : Pt F) (i : Fin n) :
    (P.map f).prob (mapPt f x) i = f (P.prob x i) := by
  rw [prob, prob, map_div₀, P.map_Ai, P.map_A]

theorem valid_iff (x : Pt F) : P.Valid x ↔ P.A x * P.D x ≠ 0 := by
  simp [Valid, D, Finset.prod_ne_zero_iff, and_comm]

theorem Ai_ne (hk : ∀ i, P.k i ≠ 0) {x : Pt F} (h : P.Valid x) (i : Fin n) :
    P.Ai x i ≠ 0 :=
  mul_ne_zero (hk i) (Finset.prod_ne_zero_iff.mpr fun j _ => h.1 j)

theorem partition {x : Pt F} (h : P.A x ≠ 0) : total (P.prob x) = 1 := by
  unfold total prob
  rw [← Finset.sum_div]
  exact div_self h

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem k_abs (h : P.Genuine) (i : Fin n) :
    P.k i = |det (P.w i) (P.w (i+1))| := by
  have t := h.turn i
  unfold k at *
  rcases h.orientation with h|h <;> simp only [h,one_mul, neg_mul] at t ⊢
  · exact (abs_of_pos t).symm
  · exact (abs_of_neg (neg_pos.mp t)).symm

theorem interior_model (h : P.Genuine) {x : Pt F} (hx : P.Inside x) :
    (∀ i, 0 < P.Ai x i) ∧ 0 < P.A x ∧ 0 < P.D x ∧ P.Valid x ∧
      (∀ i, 0 < P.prob x i) ∧ total (P.prob x) = 1 := by
  have ha : ∀ i, 0 < P.Ai x i := fun i =>
    mul_pos (h.turn i) (Finset.prod_pos fun j _ => hx j)
  have hb : 0 < P.A x :=
    Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  exact ⟨ha,hb,Finset.prod_pos fun j _ => hx j,⟨fun i => (hx i).ne', hb.ne'⟩,
    fun i => div_pos (ha i) hb,P.partition hb.ne'⟩

end Frame
namespace Frame
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (P : Frame F n)

def Strict : Prop := ∀ i j, j ≠ i → j ≠ i+1 → 0 < P.slack (P.v i) j

private theorem orient_step (hn : 3 ≤ n) (h : P.Incident) (s : P.Strict) (i : Fin n) :
    let j := i + 1
    let k := j + 1
    let a := det (P.w i) (P.w j)
    let b := det (P.w j) (P.w k)
    a ≠ 0 ∧ (0 < a ↔ 0 < b) := by
  intro j k a b
  have near : ∀ t : Fin n, t + 1 ≠ t := by
    intro t ht
    have ho : (1 : Fin n) = 0 := add_left_cancel (ht.trans (add_zero t).symm)
    have := congrArg Fin.val ho
    simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at this
  have far : ∀ t : Fin n, t + 1 + 1 ≠ t := by
    intro t ht
    rw [add_assoc] at ht
    have ho : (1 + 1 : Fin n) = 0 := add_left_cancel (ht.trans (add_zero t).symm)
    have := congrArg Fin.val ho
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n by omega),
      Nat.mod_eq_of_lt (show 2 < n by omega)] at this
  let m := i-1
  have hm : m+1 = i := sub_add_cancel _ _
  have hmj : j ≠ m := by simpa only [hm] using far m
  have hp : 0 < P.slack (P.v j) i := s j i (near i).symm (far i).symm
  have hq : 0 < P.slack (P.v i) k := s i k (far i) (near j)
  have hr : 0 < P.slack (P.v m) j := s m j hmj (by rw [hm]; exact near i)
  have se (u v : Pt F) (l : Fin n) (hv : P.slack v l = 0) :
      P.slack u l = dot (P.w l) (u-v) := by
    unfold slack dot at *
    rw [eq_neg_of_add_eq_zero_left hv]
    simp only [Prod.fst_sub,Prod.snd_sub]
    ring
  have hm0 := (h m).2
  rw [hm] at hm0
  have hi0 := (h i).1
  have hj0 : P.slack (P.v i) j = 0 := (h i).2
  let e := P.v j - P.v i
  let f := P.v m - P.v i
  have ez : dot (P.w j) e = 0 := (se _ _ _ hj0).symm.trans (h j).1
  have fz : dot (P.w i) f = 0 := (se _ _ _ hi0).symm.trans hm0
  rw [se _ _ _ hi0] at hp
  rw [se _ _ _ hj0] at hr
  have hk0 : P.slack (P.v j) k = 0 := (h j).2
  rw [se _ _ _ hk0] at hq
  have hq' : dot (P.w k) e < 0 := by
    simp only [e,dot,Prod.fst_sub,Prod.snd_sub] at hq ⊢
    linarith
  have h1 : a * det e f =
      dot (P.w i) e * dot (P.w j) f - dot (P.w j) e * dot (P.w i) f := by
    unfold a det dot
    ring
  rw [ez, fz, zero_mul, sub_zero] at h1
  have h2 : b * dot (P.w i) e + a * dot (P.w k) e =
      det (P.w i) (P.w k) * dot (P.w j) e := by
    unfold b a det dot
    ring
  rw [ez,mul_zero] at h2
  have hp' : 0 < dot (P.w i) e := hp
  have hr' : 0 < dot (P.w j) f := hr
  refine ⟨left_ne_zero_of_mul (show a * det e f ≠ 0 by rw [h1]; exact (mul_pos hp' hr').ne'), ?_⟩
  constructor
  · intro ha
    exact pos_of_mul_pos_left (by linarith [mul_neg_of_pos_of_neg ha hq'] :
      0 < b * dot (P.w i) e) hp.le
  · intro hb
    exact pos_of_mul_neg_left (by linarith [mul_pos hb hp'] :
      a * dot (P.w k) e < 0) hq'.le

def oriented : Frame F n :=
  { P with sense := if 0 < det (P.w 0) (P.w (0+1)) then 1 else -1 }

open scoped Fin.NatCast in
theorem orient (hn : 3 ≤ n) (h : P.Incident) (s : P.Strict) : P.oriented.Genuine := by
  let a := fun i : Fin n => det (P.w i) (P.w (i+1))
  have step : ∀ i : Fin n, (0 < a i ↔ 0 < a (i+1)) :=
    fun i => (P.orient_step hn h s i).2
  have loop : ∀ j : ℕ, (0 < a 0 ↔ 0 < a (j : Fin n)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      exact ih.trans (step _)
  refine ⟨hn, ?_, h, s, ?_⟩
  · unfold oriented
    split <;> simp
  · intro i
    have hi := loop i.val
    have hcast : (i.val : Fin n) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hcast] at hi
    change 0 < (if 0 < a 0 then 1 else -1) * a i
    split
    · next e => simpa using hi.mp e
    · next e =>
        have ne : a i ≠ 0 := (P.orient_step hn h s i).1
        have neg : a i < 0 := lt_of_le_of_ne (not_lt.mp (mt hi.mpr e)) ne
        simpa using neg

theorem map_genuine_real {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (P : Frame F n) (h : P.Genuine) (f : F →+* ℝ) (hf : StrictMono f) :
    (P.map f).Genuine := by
  have pos (x : F) (hx : 0 < x) : 0 < f x := by
    simpa only [map_zero] using hf hx
  refine ⟨h.size,?_,P.map_incident f h.incident,?_,?_⟩
  · rcases h.orientation with a|a <;> simp [map,a]
  · intro i j hi hj
    change 0 < (P.map f).slack (mapPt f (P.v i)) j
    rw [P.map_slack]
    exact pos _ (h.strict i j hi hj)
  · intro i
    rw [P.map_k]
    exact pos _ (h.turn i)

end Frame

theorem R13_MODEL {F L : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field L] (P : Frame F n) (hn : 3 ≤ n) (h : P.Incident) (s : P.Strict)
    (φ : F →+* L) :
    let Q := P.oriented
    Q.Genuine ∧
    (∀ f : F →+* ℝ, StrictMono f →
      let R := Q.map f
      convexHull ℝ (Set.range R.v) = {x | ∀ i, 0 ≤ R.slack x i} ∧
      {x | R.Inside x} = interior (convexHull ℝ (Set.range R.v)) ∧
      (interior (convexHull ℝ (Set.range R.v))).Nonempty) ∧
    (∀ i, Q.k i = |det (P.w i) (P.w (i+1))|) ∧
    (∀ x, Q.Inside x → (∀ i, 0 < Q.Ai x i) ∧ 0 < Q.A x ∧ 0 < Q.D x ∧
        Q.Valid x ∧ (∀ i, 0 < Q.prob x i) ∧ total (Q.prob x) = 1) ∧
    (∀ x, (Q.map φ).D (mapPt φ x) = φ (Q.D x) ∧
      (Q.map φ).A (mapPt φ x) = φ (Q.A x) ∧
      (∀ i, (Q.map φ).Ai (mapPt φ x) i = φ (Q.Ai x i)) ∧
      (Q.Valid x → ∀ i, (Q.map φ).prob (mapPt φ x) i = φ (Q.prob x i))) ∧
    (∀ x, (Q.map φ).Valid x ↔ (Q.map φ).A x * (Q.map φ).D x ≠ 0) ∧
    ∀ x, (Q.map φ).Valid x → total ((Q.map φ).prob x) = 1 ∧
      ∀ i, (Q.map φ).prob x i ≠ 0 := by
  intro Q
  have hg : Q.Genuine := P.orient hn h s
  refine ⟨hg,fun f hf => (Q.map f).hull_geometry (Q.map_genuine_real hg f hf),
    Q.k_abs hg, fun _ => Q.interior_model hg,
    fun x => ⟨Q.map_D φ x,Q.map_A φ x,Q.map_Ai φ x,fun _ => Q.map_prob φ x⟩,
    (Q.map φ).valid_iff, fun x hx => ⟨(Q.map φ).partition hx.2, fun i => ?_⟩⟩
  have hk : ∀ j, (Q.map φ).k j ≠ 0 := by
    intro j
    rw [Q.map_k]
    intro hz
    have ho := congrArg φ (mul_inv_cancel₀ (hg.turn j).ne')
    rw [map_mul, hz, zero_mul, map_one] at ho
    exact zero_ne_one ho
  exact div_ne_zero ((Q.map φ).Ai_ne hk hx i) hx.2
end Wach
