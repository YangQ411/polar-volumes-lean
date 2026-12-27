import Wach.Covariance
import Mathlib.Tactic.LinearCombination
import Wach.Area
import Wach.Prior

noncomputable section
namespace Wach

structure Affine where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  shift : Pt ℝ

namespace Affine
variable (B : Affine)
def determinant := B.a * B.d - B.b * B.c
def linear (x : Pt ℝ) : Pt ℝ := (B.a * x.1 + B.b * x.2,B.c * x.1 + B.d * x.2)
def act (x : Pt ℝ) : Pt ℝ := B.linear x + B.shift

theorem linear_surj (hb : B.determinant ≠ 0) : Function.Surjective B.linear := by
  intro d
  refine ⟨((B.d*d.1-B.b*d.2)/B.determinant,(B.a*d.2-B.c*d.1)/B.determinant),?_⟩
  apply Prod.ext <;> simp only [linear] <;> field_simp <;> unfold determinant <;> ring

theorem linear_add (x d : Pt ℝ) : B.act (x+d) = B.act x + B.linear d := by
  apply Prod.ext <;> simp [act,linear] <;> ring

end Affine

namespace Frame
variable {n : ℕ} [NeZero n] (P Q : Frame ℝ n) (B : Affine)
    (v f : Equiv.Perm (Fin n)) (r : Fin n → ℝ)

omit [NeZero n] in
theorem affine_dot
    (hs : ∀ x i, Q.slack (B.act x) i = r i * P.slack x (f i)) (d : Pt ℝ) (i : Fin n) :
    dot (Q.w i) (B.linear d) = r i * dot (P.w (f i)) d := by
  have h := hs (0+d) i
  have h0 := hs 0 i
  rw [B.linear_add] at h
  simp only [slack,dot,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at h h0 ⊢
  linear_combination h - h0

theorem affine_k (hp : P.Genuine) (hq : Q.Genuine) (hb : B.determinant ≠ 0)
    (hl : Labelled v f) (hr : ∀ i, 0 < r i)
    (hs : ∀ x i, Q.slack (B.act x) i = r i * P.slack x (f i)) (i : Fin n) :
    Q.k i = |B.determinant|⁻¹ * r i * r (i+1) * P.k (v i) := by
  have h (j : Fin n) := P.affine_dot Q B f r hs (1,0) j
  have g (j : Fin n) := P.affine_dot Q B f r hs (0,1) j
  have e : det (Q.w i) (Q.w (i+1)) * B.determinant =
      r i * r (i+1) * det (P.w (f i)) (P.w (f (i+1))) := by
    calc
      _ = dot (Q.w i) (B.linear (1,0)) * dot (Q.w (i+1)) (B.linear (0,1)) -
        dot (Q.w i) (B.linear (0,1)) * dot (Q.w (i+1)) (B.linear (1,0)) := by
          simp only [Affine.determinant,det,dot,Affine.linear]; ring
      _ = _ := by rw [h,g,g,h]; simp only [dot,det]; ring
  have ee : |det (P.w (f i)) (P.w (f (i+1)))| = P.k (v i) := by
    rw [P.k_abs hp]
    rcases hl i with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    rw [← abs_neg (det (P.w (v i)) _)]
    congr 1
    unfold det
    ring
  have t := congrArg abs e
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (hr i),abs_of_pos (hr _),ee,← Q.k_abs hq] at t
  have hz := abs_ne_zero.mpr hb
  field_simp
  nlinarith

theorem change_area (hp : P.Genuine) (hq : Q.Genuine) (hb : B.determinant ≠ 0)
    (hl : Labelled v f) (hr : ∀ i, 0 < r i)
    (hs : ∀ x i, Q.slack (B.act x) i = r i * P.slack x (f i))
    (x : Pt ℝ) (hx : P.Inside x) :
    Q.polarArea (B.act x) = |B.determinant|⁻¹ * P.polarArea x := by
  have hy : Q.Inside (B.act x) := fun i => by rw [hs]; exact mul_pos (hr _) (hx _)
  have hv : P.Valid x := (P.interior_model hp hx).2.2.2.1
  have hz : 0 < ∏ i, r i := Finset.prod_pos fun _ _ => hr _
  obtain ⟨_,hD,hA,_⟩ := P.transport Q v f r _ hp.size x (B.act x) 0 (B.linear 0) hv hl
    (fun i => (hr i).ne') (inv_ne_zero (abs_ne_zero.mpr hb)) (fun i => (hp.turn i).ne')
    (hs x) (P.affine_dot Q B f r hs 0) (P.affine_k Q B v f r hp hq hb hl hr hs)
  rw [P.area_formula hp x hx, Q.area_formula hq _ hy,hD,hA]
  field_simp
  

end Frame

namespace Affine
variable {L : Type*} [Field L] (B : Affine) (φ : ℝ →+* L)

def extendLinear (x : Pt L) : Pt L :=
  (φ B.a * x.1 + φ B.b * x.2, φ B.c * x.1 + φ B.d * x.2)

def extend (x : Pt L) : Pt L := B.extendLinear φ x + mapPt φ B.shift

theorem extend_surj (hb : B.determinant ≠ 0) : Function.Surjective (B.extendLinear φ) := by
  have hz : φ B.determinant ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hb
  intro d
  refine ⟨((φ B.d*d.1-φ B.b*d.2)/φ B.determinant,
           (φ B.a*d.2-φ B.c*d.1)/φ B.determinant),?_⟩
  apply Prod.ext <;> simp only [extendLinear] <;> field_simp <;>
    simp only [determinant,map_sub,map_mul] <;> ring

end Affine

namespace Frame
variable {L : Type*} [Field L] {n : ℕ} [NeZero n]
    (P Q : Frame ℝ n) (B : Affine) (v f : Equiv.Perm (Fin n)) (r : Fin n → ℝ)

omit [NeZero n] in
theorem extend_dot (hs : ∀ x i, Q.slack (B.act x) i = r i * P.slack x (f i))
    (φ : ℝ →+* L) (d : Pt L) (i : Fin n) :
    dot ((Q.map φ).w i) (B.extendLinear φ d) = φ (r i) * dot ((P.map φ).w (f i)) d := by
  have h := congrArg φ (P.affine_dot Q B f r hs (1,0) i)
  have g := congrArg φ (P.affine_dot Q B f r hs (0,1) i)
  simp only [dot,Affine.linear,Affine.extendLinear,map_mul,map_add,map_one,map_zero,map]
    at h g ⊢
  linear_combination d.1 * h + d.2 * g

omit [NeZero n] in
theorem extend_slack (hs : ∀ x i, Q.slack (B.act x) i = r i * P.slack x (f i))
    (φ : ℝ →+* L) (x : Pt L) (i : Fin n) :
    (Q.map φ).slack (B.extend φ x) i = φ (r i) * (P.map φ).slack x (f i) := by
  have h := congrArg φ (hs 0 i)
  have g := P.extend_dot Q B f r hs φ x i
  simp only [slack,dot,Affine.act,Affine.linear,Affine.extend,Prod.fst_zero,Prod.snd_zero,
    Prod.fst_add,Prod.snd_add,map_mul,map_add,map_zero,mapPt,map] at h g ⊢
  linear_combination h + g

theorem extend_all (hp : P.Genuine) (hq : Q.Genuine) (hb : B.determinant ≠ 0)
    (hl : Labelled v f) (hr : ∀ i, 0 < r i)
    (hs : ∀ x i, Q.slack (B.act x) i = r i * P.slack x (f i))
    (φ : ℝ →+* L) (x : Pt L) :
    let y := B.extend φ x
    let M := P.map φ
    let N := Q.map φ
    N.D y = φ (∏ i, r i) * M.D x ∧
      N.A y = φ (|B.determinant|⁻¹ * ∏ i, r i) * M.A x ∧
      (∀ i, N.Ai y i = φ (|B.determinant|⁻¹ * ∏ j, r j) * M.Ai x (v i)) ∧
      (N.Valid y ↔ M.Valid x) := by
  intro y M N
  have nz : ∀ a : ℝ, a ≠ 0 → φ a ≠ 0 := fun _ h => (map_ne_zero_iff φ φ.injective).mpr h
  have hg : ∀ i, N.k i = φ (|B.determinant|⁻¹) * φ (r i) * φ (r (i+1)) * M.k (v i) := by
    intro i
    rw [Q.map_k,P.map_k,P.affine_k Q B v f r hp hq hb hl hr hs]
    simp only [map_mul]
  simp only [map_mul,map_prod]
  exact M.all_covariance N v f (fun i => φ (r i)) (φ (|B.determinant|⁻¹)) hp.size x y hl
    (fun i => nz _ (hr i).ne') (nz _ (inv_ne_zero (abs_ne_zero.mpr hb)))
    (P.extend_slack Q B f r hs φ x) hg

theorem extend_transport (hp : P.Genuine) (hq : Q.Genuine) (hb : B.determinant ≠ 0)
    (hl : Labelled v f) (hr : ∀ i, 0 < r i)
    (hs : ∀ x i, Q.slack (B.act x) i = r i * P.slack x (f i))
    (φ : ℝ →+* L) (x d : Pt L) (hx : (P.map φ).Valid x) :
    let y := B.extend φ x
    let e := B.extendLinear φ d
    let M := P.map φ
    let N := Q.map φ
    N.Valid y ∧
      N.D y = φ (∏ i, r i) * M.D x ∧
      N.A y = φ (|B.determinant|⁻¹ * ∏ i, r i) * M.A x ∧
      (∀ i, N.Ai y i = φ (|B.determinant|⁻¹ * ∏ j, r j) * M.Ai x (v i)) ∧
      (∀ i, N.prob y i = M.prob x (v i)) ∧
      (∀ q b, N.weighted (q,b ∘ f) y e = M.weighted (q,b) x d) ∧
      ∀ u, score (u ∘ v) (N.prob y) (N.dp y e) = score u (M.prob x) (M.dp x d) := by
  intro y e M N
  have nz : ∀ a : ℝ, a ≠ 0 → φ a ≠ 0 := fun _ h => (map_ne_zero_iff φ φ.injective).mpr h
  have hk : ∀ i, M.k i ≠ 0 := fun i => by
    rw [show M.k i = φ (P.k i) from P.map_k φ i]
    exact nz _ (hp.turn i).ne'
  have hg : ∀ i, N.k i = φ (|B.determinant|⁻¹) * φ (r i) * φ (r (i+1)) * M.k (v i) := by
    intro i
    rw [Q.map_k,P.map_k,P.affine_k Q B v f r hp hq hb hl hr hs]
    simp only [map_mul]
  simp only [map_mul,map_prod]
  exact M.transport N v f (fun i => φ (r i)) (φ (|B.determinant|⁻¹)) hp.size x y d e hx hl
    (fun i => nz _ (hr i).ne') (nz _ (inv_ne_zero (abs_ne_zero.mpr hb))) hk
    (P.extend_slack Q B f r hs φ x) (P.extend_dot Q B f r hs φ d) hg

end Frame

theorem R13_COORDINATES {n : ℕ} [NeZero n] (P Q : Frame ℝ n) (B : Affine)
    (v f : Equiv.Perm (Fin n)) (r : Fin n → ℝ)
    (hp : P.Genuine) (hq : Q.Genuine) (hb : B.determinant ≠ 0)
    (hl : Labelled v f) (hr : ∀ i, 0 < r i)
    (hs : ∀ x i, Q.slack (B.act x) i = r i * P.slack x (f i)) :
    (∀ z, P.Inside z → P.polarArea z = P.A z / (2 * P.D z) ∧
      Q.polarArea (B.act z) = |B.determinant|⁻¹ * P.polarArea z ∧
      ∀ x, P.priorD z x = P.D (z+x) / P.D z ∧
        ∀ o, P.sense * (2 * P.priorN z o x) = P.A (z+x) / P.D z) ∧
    (∀ (L : Type*) [Field L] (φ : ℝ →+* L) (x : Pt L),
      let M := P.map φ
      let N := Q.map φ
      let y := B.extend φ x
      N.D y = φ (∏ i, r i) * M.D x ∧
      N.A y = φ (|B.determinant|⁻¹ * ∏ i, r i) * M.A x ∧
      (∀ i, N.Ai y i = φ (|B.determinant|⁻¹ * ∏ j, r j) * M.Ai x (v i)) ∧
      (N.Valid y ↔ M.Valid x)) ∧
    (∀ x, Q.D (B.act x) = (∏ i, r i) * P.D x ∧
      Q.A (B.act x) = |B.determinant|⁻¹ * (∏ i, r i) * P.A x ∧
      (∀ i, Q.Ai (B.act x) i = |B.determinant|⁻¹ * (∏ j, r j) * P.Ai x (v i)) ∧
      (Q.Valid (B.act x) ↔ P.Valid x)) ∧
    (∀ (L : Type*) [Field L] (φ : ℝ →+* L), Function.Surjective (B.extendLinear φ) ∧
      ∀ x d : Pt L, (P.map φ).Valid x →
    let y := B.extend φ x
    let e := B.extendLinear φ d
    let M := P.map φ
    let N := Q.map φ
    N.Valid y ∧
      N.D y = φ (∏ i, r i) * M.D x ∧
      N.A y = φ (|B.determinant|⁻¹ * ∏ i, r i) * M.A x ∧
      (∀ i, N.Ai y i = φ (|B.determinant|⁻¹ * ∏ j, r j) * M.Ai x (v i)) ∧
      (∀ i, N.prob y i = M.prob x (v i)) ∧
      (∀ q b, N.weighted (q,b ∘ f) y e = M.weighted (q,b) x d) ∧
      ∀ u, score (u ∘ v) (N.prob y) (N.dp y e) = score u (M.prob x) (M.dp x d)) ∧
    Function.Surjective B.linear ∧
    ∀ x d, P.Valid x → Q.Valid (B.act x) ∧
      Q.D (B.act x) = (∏ i, r i) * P.D x ∧
      Q.A (B.act x) = |B.determinant|⁻¹ * (∏ i, r i) * P.A x ∧
      (∀ i, Q.Ai (B.act x) i = |B.determinant|⁻¹ * (∏ j, r j) * P.Ai x (v i)) ∧
      (∀ i, Q.prob (B.act x) i = P.prob x (v i)) ∧
      (∀ q b, Q.weighted (q,b ∘ f) (B.act x) (B.linear d) = P.weighted (q,b) x d) ∧
      ∀ u, score (u ∘ v) (Q.prob (B.act x)) (Q.dp (B.act x) (B.linear d)) =
        score u (P.prob x) (P.dp x d) :=
  ⟨fun z hz => ⟨P.area_formula hp z hz, P.change_area Q B v f r hp hq hb hl hr hs z hz,
      fun x => ⟨P.prior_D z x hz,P.prior_N hp.size z x hz⟩⟩,
    fun _ _ φ => P.extend_all Q B v f r hp hq hb hl hr hs φ,
    fun x => P.all_covariance Q v f r _ hp.size x _ hl (fun i => (hr i).ne')
      (inv_ne_zero (abs_ne_zero.mpr hb)) (hs x) (P.affine_k Q B v f r hp hq hb hl hr hs),
    fun _ _ φ => ⟨B.extend_surj φ hb, P.extend_transport Q B v f r hp hq hb hl hr hs φ⟩,
    B.linear_surj hb,
    fun x d hx => P.transport Q v f r _ hp.size x _ d _ hx hl
      (fun i => (hr i).ne') (inv_ne_zero (abs_ne_zero.mpr hb)) (fun i => (hp.turn i).ne')
      (hs x) (P.affine_dot Q B f r hs d) (P.affine_k Q B v f r hp hq hb hl hr hs)⟩

end Wach
