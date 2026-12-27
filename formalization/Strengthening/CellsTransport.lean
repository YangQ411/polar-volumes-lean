import Strengthening.CellsCov
import Strengthening.CubicGeo

noncomputable section
namespace Strengthening
open Wach
variable {n : ℕ} [NeZero n]
set_option maxHeartbeats 2000000

/-- Vertex, cell and edge permutations for the two signs of a coordinate change. -/
theorem edge_transport (p : Fin n → Pt ℝ) (hp : (edgeFrame p).Genuine)
    (B : Affine) (hb : B.determinant ≠ 0) :
    ∃ e v f : Equiv.Perm (Fin n),
      (0 < B.determinant → ∀ i, e i = i ∧ v i = i ∧ f i = i) ∧
      (B.determinant < 0 → ∀ i, e i = -i ∧ v i = -i-1-1 ∧ f i = -i-1) ∧
      let q := B.act ∘ p ∘ e
      (edgeFrame q).Genuine ∧ Labelled v f ∧
      (∀ i, (edgeFrame q).v i = B.act ((edgeFrame p).v (v i))) ∧
      (∀ x i, (edgeFrame q).slack (B.act x) i =
        |B.determinant| * (edgeFrame p).slack x (f i)) := by
  rcases lt_or_gt_of_ne hb with h|h
  · let e : Equiv.Perm (Fin n) := Equiv.neg _
    let v := (e.trans (Equiv.subRight (1:Fin n))).trans (Equiv.subRight (1:Fin n))
    let f := e.trans (Equiv.subRight (1:Fin n))
    let q := B.act ∘ p ∘ e
    have ev (i) : v i + 1 = e (i+1) := by
      change -i-1-1+1 = -(i+1)
      abel
    have ef (i) : f i = e (i+1) := by change -i-1 = -(i+1); abel
    have fe (i) : f i + 1 = e i := sub_add_cancel (e i) (1:Fin n)
    have hc (x i) : (edgeFrame q).slack (B.act x) i =
        |B.determinant| * (edgeFrame p).slack x (f i) := by
      rw [edge_slack,edge_slack,abs_of_neg h,fe,ef]
      simp [q,Affine.act,Affine.linear,Affine.determinant,det]
      ring
    refine ⟨e,v,f,fun h' => (h.not_ge h'.le).elim,fun _ _ => ⟨rfl,rfl,rfl⟩,?_,?_,?_,hc⟩
    · apply edge_genuine q hp.size
      intro i j a b
      rw [← edge_slack]
      change 0 < (edgeFrame q).slack (B.act (p (e j))) i
      rw [hc,edge_slack]
      exact mul_pos (abs_pos.mpr hb) (side_pos p hp _ _ (by rw [ef]; exact e.injective.ne b)
        (by rw [fe]; exact e.injective.ne a))
    · intro i
      right
      refine ⟨(ef i).trans (ev i).symm,?_⟩
      apply add_right_cancel (b := (1:Fin n))
      rw [fe,ev]
    intro i
    change B.act (p (e (i+1))) = B.act (p (v i+1))
    rw [ev]
  · let e := Equiv.refl (Fin n)
    let q := B.act ∘ p ∘ e
    have hc (x i) : (edgeFrame q).slack (B.act x) i =
        |B.determinant| * (edgeFrame p).slack x i := by
      rw [edge_slack,edge_slack,abs_of_pos h]
      simp [q,e,Affine.act,Affine.linear,Affine.determinant,det]
      ring
    refine ⟨e,e,e,fun _ _ => ⟨rfl,rfl,rfl⟩,fun h' => (h.not_ge h'.le).elim,
      ?_,fun _ => Or.inl ⟨rfl,rfl⟩,fun _ => rfl,hc⟩
    apply edge_genuine q hp.size
    intro i j a b
    rw [← edge_slack]
    change 0 < (edgeFrame q).slack (B.act (p j)) i
    rw [hc,edge_slack]
    exact mul_pos (abs_pos.mpr hb) (side_pos p hp i j a b)

def scaleRows (P : Frame ℝ n) (r : Fin n → ℝ) : Frame ℝ n :=
  { P with c := fun i => r i * P.c i, w := fun i => r i • P.w i }

theorem row_transport (P : Frame ℝ n) (hp : P.Genuine)
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    let Q := scaleRows P r
    Q.Genuine ∧ ∀ x, (∀ i, Q.slack x i = r i * P.slack x i) ∧
      (∀ i, Q.Ai x i = (∏ j, r j) * P.Ai x i) ∧ Q.prob x = P.prob x := by
  let Q := scaleRows P r
  have hs (x i) : Q.slack x i = r i * P.slack x i := by
    simp [Q,scaleRows,Frame.slack,dot]; ring
  have hk (i) : Q.k i = 1 * r i * r (i+1) * P.k i := by
    simp [Q,scaleRows,Frame.k,det]; ring
  refine ⟨⟨hp.size,hp.orientation,?_,?_,?_⟩,fun x => ⟨hs x,?_⟩⟩
  · intro i
    change Q.slack (P.v i) i = 0 ∧ Q.slack (P.v i) (i+1) = 0
    rw [hs,hs,(hp.incident i).1,(hp.incident i).2,mul_zero,mul_zero]
    exact ⟨rfl,rfl⟩
  · intro i j a b
    change 0 < Q.slack (P.v i) j
    rw [hs]
    exact mul_pos (hr j) (hp.strict i j a b)
  · intro i
    change 0 < Q.k i
    rw [hk]
    exact mul_pos (mul_pos (mul_pos one_pos (hr _)) (hr _)) (hp.turn i)
  let e := Equiv.refl (Fin n)
  obtain ⟨_,a,b,_⟩ := P.all_covariance Q e e r 1 hp.size x x
    (fun _ => Or.inl ⟨rfl,rfl⟩) (fun i => (hr i).ne') one_ne_zero (hs x) hk
  simp only [one_mul,e,Equiv.refl_apply] at a b
  refine ⟨b,?_⟩
  funext i
  change Q.Ai x i / Q.A x = _
  rw [a,b,mul_div_mul_left _ _ (Finset.prod_pos (fun i _ => hr i)).ne']
  rfl

omit [NeZero n] in
theorem affine_fiber (B : Affine) (e : Equiv.Perm (Fin n)) (p : Fin n → Pt ℝ)
    (z : Pt ℝ) (s : ℝ) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) (hm : total t = s)
    (hx : ∑ i, t i * (p i).1 = s*z.1) (hy : ∑ i, t i * (p i).2 = s*z.2) :
    let q := (B.act ∘ p) ∘ e
    let u := t ∘ e
    (∀ i, 0 ≤ u i) ∧ total u = s ∧
    (∑ i, u i * (q i).1) = s * (B.act z).1 ∧ (∑ i, u i * (q i).2) = s * (B.act z).2 ∧
    F q u = |B.determinant| * F p t := by
  have tr (a b c : ℝ) :
      (∑ i, t (e i) * (a*(p (e i)).1+b*(p (e i)).2+c)) = s*(a*z.1+b*z.2+c) := by
    rw [Equiv.sum_comp e (fun i => t i * (a*(p i).1+b*(p i).2+c))]
    have eq (i) : t i * (a*(p i).1+b*(p i).2+c) =
        a*(t i*(p i).1)+b*(t i*(p i).2)+t i*c := by ring
    simp_rw [eq]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ← Finset.sum_mul,hx,hy,show ∑ i, t i = s from hm]
    ring
  exact ⟨fun i => ht (e i),(Equiv.sum_comp e t).trans hm,tr B.a B.b B.shift.1,
    tr B.c B.d B.shift.2,(F_relabel e _ t).trans (F_affine B p t)⟩

end Strengthening
