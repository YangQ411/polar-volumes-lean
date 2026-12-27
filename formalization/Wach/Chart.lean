import Wach.Closure

noncomputable section
namespace Wach.Frame
open MvPolynomial
variable {K : Type*} [Field K] {n : ℕ} [NeZero n] (P : Frame K n)

def baryPoly : Pt (MvPolynomial (Fin n) K) :=
  (∑ i, X i * C (P.v i).1, ∑ i, X i * C (P.v i).2)

omit [NeZero n] in
theorem eval_baryPoly (p : Fin n → K) : mapPt (eval p) P.baryPoly = P.bary p := by
  simp [mapPt,baryPoly,bary]

theorem eval_polyAi (p : Fin n → K) (i : Fin n) :
    eval p ((P.map C).Ai P.baryPoly i) = P.Ai (P.bary p) i := by
  rw [← map_Ai, P.eval_baryPoly]
  have he : (P.map (C : K →+* MvPolynomial (Fin n) K)).map (eval p) = P := by
    simp [map]
  rw [he]

theorem closure_inverse (hn : 3 ≤ n) (hi : P.Incident)
    (p : Fin n → K) (h : AffClosure P.rationalImage p) (hp : P.A (P.bary p) ≠ 0) :
    P.prob (P.bary p) = p := by
  ext i
  let F := (P.map (C : K →+* MvPolynomial (Fin n) K)).Ai P.baryPoly i -
    X i * (P.map C).A P.baryPoly
  have he (q : Fin n → K) : eval q F = P.Ai (P.bary q) i - q i * P.A (P.bary q) := by
    simp only [F,map_sub,map_mul,eval_X,A,map_sum,P.eval_polyAi]
  have t := h F (by
    rintro _ ⟨x,hx,rfl⟩
    rw [he,P.precision hn hi x hx.2,prob,div_mul_cancel₀ _ hx.2, sub_self])
  rw [he] at t
  exact (div_eq_iff hp).mpr (sub_eq_zero.mp t)

theorem model_point (hk : ∀ i, P.k i ≠ 0) (x : Pt K) (h : P.Valid x) : P.modelOpen (P.prob x) :=
  ⟨fun _ hF => hF _ ⟨x,h,rfl⟩,fun i => div_ne_zero (P.Ai_ne hk h i) h.2⟩

def chartEquiv (hn : 3 ≤ n) (hi : P.Incident) (hk : ∀ i, P.k i ≠ 0) :
    {x // P.Valid x} ≃ {p // P.modelOpen p ∧ P.Valid (P.bary p)} where
  toFun x := ⟨P.prob x, P.model_point hk x x.property,
    by rw [P.precision hn hi x x.property.2]; exact x.property⟩
  invFun p := ⟨P.bary p,p.property.2⟩
  left_inv x := Subtype.ext (P.precision hn hi x x.property.2)
  right_inv p := Subtype.ext (P.closure_inverse hn hi p p.property.1.1 p.property.2.2)

end Wach.Frame
