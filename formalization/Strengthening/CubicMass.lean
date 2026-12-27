import Strengthening.CubicGeo

noncomputable section
namespace Strengthening
open Wach

/-- One step of the quadratic expansion along the closing chain.
U and V are successive values of the telescoping primitive, W its final value. -/
theorem quadratic_step (q d U V W : Pt ℝ) (r u v M H : ℝ)
    (he : U = v • q + V) (hd : det V q = -1) :
    det ((u + r*v) • q) (d + r • (V-W)) +
      (r * (2*M + det (V+W) d) + r^2 * (H - det V W)) =
    det (u • q) d + (r * (2*(u+M) + det (U+W) (u • q + d)) +
      r^2 * (v+H - det U W)) := by
  rw [he]
  simp [det] at hd ⊢
  linear_combination -(2*r*u + r^2*v) * hd

variable {n : ℕ} [NeZero n]

def start (b : Fin n) (l : List (Fin n)) := l.headD b

theorem next_start (i b : Fin n) (l : List (Fin n))
    (hl : ((i::l) ++ [b]).IsChain (fun x y => y = x+1)) :
    start b l = i+1 ∧ (l ++ [b]).IsChain (fun x y => y = x+1) := by
  cases l <;> simpa [List.isChain_cons_cons,start] using hl

theorem quadratic_expansion (q E : Fin n → Pt ℝ) (v : Fin n → ℝ)
    (he : ∀ i, E i = v i • q i + E (i+1))
    (hd : ∀ i, det (E (i+1)) (q i) = -1)
    (u : Fin n → ℝ) (r : ℝ) (b : Fin n) (l : List (Fin n))
    (hl : (l ++ [b]).IsChain (fun x y => y = x+1)) :
    displacement (steps q (u + r • v) l) =
      displacement (steps q u l) + r • (E (start b l)-E b) ∧
    area (steps q (u + r • v) l) = area (steps q u l) +
      (r * (2 * mass (steps q u l) + det (E (start b l)+E b) (displacement (steps q u l))) +
      r^2 * (mass (steps q v l) - det (E (start b l)) (E b))) := by
  induction l with
  | nil => simp [steps,start,displacement,area,mass,det,mul_comm]
  | cons i l ih =>
    obtain ⟨hx,ht⟩ := next_start i b l hl
    obtain ⟨h₁,h₂⟩ := ih ht
    rw [hx] at h₁ h₂
    simp only [steps_cons,area,mass,displacement,h₁,h₂,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    constructor
    · change (u i + r * v i) • q i + _ = u i • q i + _ + r • (E i - E b)
      rw [he i]
      apply Prod.ext <;> simp <;> ring
    · rw [← add_assoc,add_comm _ (area _),add_assoc,add_comm (det _ _) (area _),add_assoc (area _)]
      exact congrArg (area (steps q u l) + ·)
        (quadratic_step (q i) (displacement (steps q u l)) (E i) (E (i+1)) (E b)
          r (u i) (v i) (mass (steps q u l)) (mass (steps q v l)) (he i) (hd i))

def primitive (p : Fin n → Pt ℝ) (z : Pt ℝ) (i : Fin n) :=
  ((edgeFrame p).slack z (i-1))⁻¹ • (p i - p (i-1))

theorem local_primitive (x y w : Pt ℝ) (h₁ : 0 < det x y) (h₂ : 0 < det y w) :
    (det x y)⁻¹ • (y-x) =
      (det (y-x) (w-x) / (det x y * det y w)) • y + (det y w)⁻¹ • (w-y) ∧
    det ((det y w)⁻¹ • (w-y)) y = -1 := by
  constructor
  · apply Prod.ext <;> simp only [Prod.smul_def,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,
      Prod.snd_add,smul_eq_mul]
    all_goals field_simp; simp [det]; ring
  · have he : det ((det y w)⁻¹ • (w-y)) y = -det y w / det y w := by
      simp [det,div_eq_mul_inv]; ring
    rw [he,neg_div,div_self h₂.ne']

theorem primitive_eq (p : Fin n → Pt ℝ) (z : Pt ℝ) (hz : (edgeFrame p).Inside z)
    (i : Fin n) :
    primitive p z i = ell p 1 z i • shifted p z i + primitive p z (i+1) ∧
      det (primitive p z (i+1)) (shifted p z i) = -1 := by
  have h := local_primitive (p (i-1)-z) (p i-z) (p (i+1)-z)
    (by simpa only [sub_add_cancel] using
      (show 0 < det (p (i-1)-z) (p (i-1+1)-z) by rw [adjacent_det]; exact hz _))
    (by rw [adjacent_det]; exact hz _)
  have h₁ : det (p (i-1)-z) (p i-z) = (edgeFrame p).slack z (i-1) := by
    simpa only [sub_add_cancel] using adjacent_det p z (i-1)
  simp only [primitive,ell,liftDet,shifted,add_sub_cancel_right,hdet_eq,one_mul]
  simpa only [h₁,adjacent_det,sub_sub_sub_cancel_right] using h

theorem finrange_start : start (0:Fin n) (List.finRange n) = 0 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => simp [start,List.finRange_succ]

theorem full_expansion (p : Fin n → Pt ℝ) (z : Pt ℝ) (hz : (edgeFrame p).Inside z)
    (u : Fin n → ℝ) (hc : Closed p z u) (r : ℝ) :
    Closed p z (u + r • ell p 1 z) ∧
    Q p z (u + r • ell p 1 z) =
      Q p z u + (r * (2 * total u) + r^2 * total (ell p 1 z)) := by
  have h := quadratic_expansion (shifted p z) (primitive p z) (ell p 1 z)
    (fun i => (primitive_eq p z hz i).1) (fun i => (primitive_eq p z hz i).2)
    u r 0 (List.finRange n) cyclic_range
  rw [closed_iff] at hc ⊢
  simpa [Q,hc,finrange_start,mass_sum,det,mul_comm] using h

end Strengthening
