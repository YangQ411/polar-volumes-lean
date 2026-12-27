import Strengthening.Cells
import Strengthening.CubicDef
noncomputable section
namespace Strengthening
open Wach Set
variable {n : ℕ} [NeZero n]

theorem II1_covariance (P Q : Frame ℝ n) (B : Affine)
    (v f : Equiv.Perm (Fin n)) (r : Fin n → ℝ)
    (hp : P.Genuine) (hq : Q.Genuine) (hb : B.determinant ≠ 0)
    (hl : Labelled v f) (hr : ∀ i, 0 < r i)
    (hc : ∀ x i, Q.slack (B.act x) i = r i * P.slack x (f i))
    (hv : ∀ i, Q.v i = B.act (P.v (v i))) (s : ℝ) (hs : 0 < s) :
    (∀ i, Q.k i = |B.determinant|⁻¹ * r i * r (i+1) * P.k (v i)) ∧
    (∀ t : Fin n → ℝ, F Q.v (t ∘ v) = |B.determinant| * F P.v t) ∧
    (∀ z, P.Inside z → Q.Inside (B.act z) ∧
      Q.polarArea (B.act z) = |B.determinant|⁻¹ * P.polarArea z ∧
      (∀ i, Q.Ai (B.act z) i = |B.determinant|⁻¹ * (∏ j, r j) * P.Ai z (v i)) ∧
      (∀ i, param Q s (B.act z) i / s = P.prob z (v i)) ∧
      F Q.v (param Q s (B.act z)) = |B.determinant| * F P.v (param P s z)) ∧
    (∀ z, P.Inside z → IsMinOn P.polarArea {x | P.Inside x} z →
      IsMinOn Q.polarArea {y | Q.Inside y} (B.act z)) := by
  have hF (t : Fin n → ℝ) : F Q.v (t ∘ v) = |B.determinant| * F P.v t := by
    have g : Q.v = (B.act ∘ P.v) ∘ v := funext hv
    rw [g,F_relabel,F_affine]
  have ht (x : Pt ℝ) : Q.Inside (B.act x) ↔ P.Inside x := by
    constructor
    · intro hy j
      obtain ⟨i,rfl⟩ := f.surjective j
      have a := hy i
      rw [hc] at a
      exact pos_of_mul_pos_right a (hr i).le
    · intro hx i
      rw [hc]
      exact mul_pos (hr i) (hx _)
  have harea := P.change_area Q B v f r hp hq hb hl hr hc
  refine ⟨P.affine_k Q B v f r hp hq hb hl hr hc,hF,?_,?_⟩
  · intro z hz
    have he := (prob_covariance P Q B v f r hp hq hb hl hr hc z hz s).2
    have hA := (R13_COORDINATES.{0,0} P Q B v f r hp hq hb hl hr hc).2.2.1 z
    refine ⟨(ht _).mpr hz,harea _ hz,hA.2.2.1,?_,?_⟩
    · intro i
      rw [he,param,mul_div_cancel_left₀ _ hs.ne']
    · rw [show param Q s (B.act z) = param P s z ∘ v from funext he]
      exact hF _
  · intro z hz hm y hy
    obtain ⟨x,hx⟩ := B.linear_surj hb (y-B.shift)
    have e : B.act x = y := by rw [Affine.act,hx,sub_add_cancel]
    subst y
    have h := (ht x).mp hy
    change Q.polarArea _ ≤ Q.polarArea _
    rw [harea z hz,harea x h]
    exact mul_le_mul_of_nonneg_left (hm h) (by positivity)

theorem edge_rotate_cubic (p : Fin n → Pt ℝ) (t : Fin n → ℝ) :
    F (edgeFrame p).v (fun i => t (i+1)) = F p t :=
  F_relabel (Equiv.addRight (1:Fin n)) p t

theorem psi_cubic (p : Fin n → Pt ℝ) (s : ℝ) (z : Pt ℝ)
    (hp : (edgeFrame p).Genuine) (hs : 0 < s) (hz : (edgeFrame p).Inside z) :
    F (edgeFrame p).v (param (edgeFrame p) s z) = F p (psi p s z) := by
  have e : param (edgeFrame p) s z = fun i => psi p s z (i+1) :=
    funext fun i => (psi_shift p s z hp hs hz i).symm
  rw [e,edge_rotate_cubic]

end Strengthening
