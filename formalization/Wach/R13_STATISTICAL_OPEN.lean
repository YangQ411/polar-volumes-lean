import Wach.Density
import Wach.Chart

noncomputable section
namespace Wach
open MvPolynomial Filter Topology
variable {n : ℕ} [NeZero n]

namespace Frame
variable (P : Frame ℝ n)

def complexFrame := P.map Complex.ofRealHom
def realImage : Set (Fin n → ℂ) :=
  (fun x => fun i => (P.prob x i : ℂ)) '' {x | P.Inside x}

theorem complex_k (h : P.Genuine) (i : Fin n) : P.complexFrame.k i ≠ 0 := by
  rw [complexFrame, P.map_k]
  simpa using (h.turn i).ne'

theorem real_subset (h : P.Genuine) : P.realImage ⊆ P.complexFrame.rationalImage := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨mapPt Complex.ofRealHom x, ?_, funext (P.map_prob Complex.ofRealHom x)⟩
  change (P.map Complex.ofRealHom).Valid _
  rw [valid_iff,P.map_A,P.map_D,← map_mul]
  simpa using (P.valid_iff x).mp (P.interior_model h hx).2.2.2.1

theorem density (h : P.Genuine) (F : MvPolynomial (Fin n) ℂ)
    (hf : ∀ q ∈ P.realImage, ∀ c : ℂ, c ≠ 0 → eval (c • q) F = 0) :
    ∀ q ∈ P.complexFrame.rationalImage, ∀ c : ℂ, c ≠ 0 → eval (c • q) F = 0 := by
  let Q := P.complexFrame
  let z := mapPt Complex.ofRealHom
  have real (c : ℂ) (hc : c ≠ 0) (x : Pt ℝ) (hx : P.Inside x) :
      eval (c • Q.Ai (z x)) F = 0 := by
    have hr : Q.prob (z x) ∈ P.realImage := ⟨x,hx,(funext (P.map_prob Complex.ofRealHom x)).symm⟩
    have ha : Q.A (z x) ≠ 0 := by
      unfold Q complexFrame z
      rw [P.map_A]
      simpa using (P.interior_model h hx).2.1.ne'
    have he : c • Q.Ai (z x) = (c * Q.A (z x)) • Q.prob (z x) := by
      ext i
      simp only [Pi.smul_apply,smul_eq_mul,prob]
      field_simp
    rw [he]
    exact hf _ hr _ (mul_ne_zero hc ha)
  obtain ⟨x,hx⟩ := P.inside_exists h
  have whole (c : ℂ) (hc : c ≠ 0) (y : Pt ℝ) : eval (c • Q.Ai (z y)) F = 0 := by
    have e : line (z x) (z (y-x)) 1 = z y := by simp [line,z,mapPt]
    rw [← e]
    apply Q.extend_line
    filter_upwards [P.inside_line x (y-x) hx] with t ht
    unfold z
    rw [ofReal_line]
    exact real c hc _ ht
  rintro _ ⟨y,hy,rfl⟩ c hc
  let a := (y.1.re,y.2.re)
  let b := (y.1.im,y.2.im)
  have e : line (z a) (z b) Complex.I = y := by
    apply Prod.ext <;> simp [line,z,a,b,mapPt,mul_comm Complex.I]
  have hv : Q.A y ≠ 0 := hy.2
  change eval (c • Q.prob y) F = 0
  have eb : c • Q.prob y = (c / Q.A y) • Q.Ai y := by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,prob]
    field_simp
  rw [eb]
  have eh := Q.extend_line (z a) (z b) (c/Q.A y) F (by
    filter_upwards with t
    unfold z
    rw [ofReal_line]
    exact whole _ (div_ne_zero hc hv) _)
  simpa only [e] using eh Complex.I

theorem cone_eq (h : P.Genuine) (p : Fin n → ℂ) :
    ConeClosure P.realImage p ↔ ConeClosure P.complexFrame.rationalImage p :=
  ⟨fun e F hF => e F (fun q hq => hF q (P.real_subset h hq)),
    fun e F hF => e F (P.density h F hF)⟩

end Frame

theorem R13_STATISTICAL_OPEN (P : Frame ℝ n) (h : P.Genuine) :
    let Q := P.complexFrame
    (∀ p, ConeClosure P.realImage p ↔ ConeClosure Q.rationalImage p) ∧
    (∀ q, total q ≠ 0 → ((ConeClosure P.realImage q ∧ ∀ i, q i ≠ 0) ↔ Q.modelOpen (normalized q))) ∧
    (∀ p, Q.modelOpen p → total p = 1) ∧
    (∀ x, Q.Valid x → Q.modelOpen (Q.prob x) ∧ Q.bary (Q.prob x) = x) ∧
    (∀ p, Q.modelOpen p → Q.Valid (Q.bary p) → Q.prob (Q.bary p) = p) ∧
    Nonempty ({x // Q.Valid x} ≃ {p // Q.modelOpen p ∧ Q.Valid (Q.bary p)}) := by
  intro Q
  have hi : Q.Incident := P.map_incident _ h.incident
  have hk : ∀ i, Q.k i ≠ 0 := P.complex_k h
  refine ⟨P.cone_eq h,?_,fun p hp => Q.closure_total p hp.1,
    fun x hx => ⟨Q.model_point hk x hx,Q.precision h.size hi x hx.2⟩,
    fun p hp hv => Q.closure_inverse h.size hi p hp.1 hv.2,
    ⟨Q.chartEquiv h.size hi hk⟩⟩
  intro q hq
  rw [P.cone_eq h,normalized_closure Q.rationalImage_total q hq]
  simp [Frame.modelOpen,normalized,hq,Q]

end Wach
