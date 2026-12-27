import Strengthening.Cells
import Strengthening.CubicDef
import Strengthening.Rank
import Toric.Many

/-! Transport of a cubic and its optimal image back to the original torus. -/
noncomputable section
namespace Strengthening
open Wach P3A Extremal Matrix
open scoped Matrix IntermediateField
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 900000
set_option maxRecDepth 3500

variable {n : ℕ}

def rayRow (A : Mat ℝ) (p : Pt ℝ) : E 3 := vecMul ![p.1,p.2,1] A

def originalF (u : Fin n → E 3) (t : Fin n → ℝ) :=
  triples (fun i j k =>
    |(Matrix.of ![u i,u j,u k]).det| * t i * t j * t k) (List.finRange n)

theorem row_minor (A : Mat ℝ) (p q r : Pt ℝ) :
    (Matrix.of ![rayRow A p,rayRow A q,rayRow A r]).det =
      Wach.det (q-p) (r-p) * A.det := by
  let B : Mat ℝ := Matrix.of ![![p.1,p.2,1],![q.1,q.2,1],![r.1,r.2,1]]
  have e : Matrix.of ![rayRow A p,rayRow A q,rayRow A r] = B*A := by
    ext i j
    fin_cases i <;> rfl
  rw [e,Matrix.det_mul]
  congr 1
  simp [Matrix.det_fin_three,B,Wach.det]
  ring

theorem original_cubic (p : Fin n → Pt ℝ) (A : Mat ℝ) (t : Fin n → ℝ) :
    originalF (rayRow A ∘ p) t = |A.det| * F p t := by
  unfold originalF F
  rw [← triples_smul]
  congr 1
  funext i j k
  simp only [Function.comp_apply,row_minor,minor,abs_mul]
  ring

variable [NeZero n]

theorem original_image (p : Fin n → Pt ℝ) (s : ℝ) (z : Pt ℝ)
    (hp : (edgeFrame p).Genuine) (hs : 0 < s) (hz : (edgeFrame p).Inside z)
    (A : Mat ℝ) :
    ∑ i, psi p s z i • rayRow A (p i) = (s/3) • vecMul ![3*z.1,3*z.2,3] A := by
  obtain ⟨_,_,_,_,ht,hx,hy⟩ := II1_formula p s z hp hs hz
  simp only [rayRow,← Matrix.smul_vecMul,← Matrix.sum_vecMul]
  congr 1
  funext i
  fin_cases i
  · simp [Finset.sum_apply,hx]; ring
  · simp [Finset.sum_apply,hy]; ring
  · unfold total at ht
    simp [Finset.sum_apply,ht]

def ToricScale (p : Fin n → Pt ℝ) (z : Pt ℝ) (b : E 3) (v : ℝ) (A : Mat ℝ) : Prop :=
  let Δ := |A.det|
  let opt := fun s => F p (psi p s z)
  let image := fun s => ∑ i, psi p s z i • rayRow A (p i)
  (∀ t, originalF (rayRow A ∘ p) t = Δ * F p t) ∧
  (∀ s : ℝ, 0 < s →
    opt s = s^3 / (27*Δ*v) ∧ image s = (s/3) • b ∧
    originalF (rayRow A ∘ p) (psi p s z) = s^3 / (27*v)) ∧
  opt 3 = 1/(Δ*v) ∧ opt 2 = 8/(27*Δ*v) ∧ (27/32)*opt 2 = 1/(4*Δ*v) ∧
  image 3 = b ∧ image 2 = (2/3:ℝ) • b ∧
  (Δ = 1 → opt 3 = 1/v ∧ (27/32)*opt 2 = 1/(4*v))

theorem toric_scale (p : Fin n → Pt ℝ) (z : Pt ℝ) (b : E 3) (v : ℝ) (A : Mat ℝ)
    (hp : (edgeFrame p).Genuine) (hz : (edgeFrame p).Inside z)
    (hA : A.det ≠ 0) (hb : vecMul ![3*z.1,3*z.2,3] A = b)
    (hv : v = 2 * (edgeFrame p).polarArea z / (27 * |A.det|))
    (hf : ∀ s : ℝ, 0 < s → F p (psi p s z) = s^3 / (2 * (edgeFrame p).polarArea z)) :
    ToricScale p z b v A := by
  let Δ := |A.det|
  have hΔ : Δ ≠ 0 := abs_ne_zero.mpr hA
  have hden : 27*Δ*v = 2*(edgeFrame p).polarArea z := by
    rw [hv]
    exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hΔ)
  have val (s : ℝ) (hs : 0 < s) : F p (psi p s z) = s^3/(27*Δ*v) :=
    (hf s hs).trans (by rw [hden])
  have im (s : ℝ) (hs : 0 < s) :
      ∑ i, psi p s z i • rayRow A (p i) = (s/3) • b := by
    rw [original_image p s z hp hs hz A,hb]
  have v3 : F p (psi p 3 z) = 1/(Δ*v) := by
    rw [val 3 (by norm_num)]
    ring
  have v2 : F p (psi p 2 z) = 8/(27*Δ*v) := by
    rw [val 2 (by norm_num)]
    norm_num
  have v2' : (27/32) * F p (psi p 2 z) = 1/(4*Δ*v) := by
    rw [v2]
    ring
  refine ⟨original_cubic p A,fun s hs => ⟨val s hs,im s hs,?_⟩,v3,v2,v2',?_,im 2 (by norm_num),?_⟩
  · rw [original_cubic,val s hs]
    change Δ * (s^3/(27*Δ*v)) = s^3/(27*v)
    rw [show 27*Δ*v = (27*v)*Δ by ring,← div_div, mul_div_cancel₀ _ hΔ]
  · simpa using im 3 (by norm_num)
  · intro e
    change Δ = 1 at e
    simp only [v3,v2',e,one_mul,mul_one,and_self]

end Strengthening
