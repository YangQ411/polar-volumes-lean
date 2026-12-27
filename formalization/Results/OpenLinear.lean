import Results.LiftedProduct
noncomputable section
namespace PolarVolumes.OpenPath
open Lifted Filter
open scoped Topology
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8000

variable {K Q : Type} [TopologicalSpace K] [DiscreteTopology K] {w : K → K → ℝ} {p : K → Q}

theorem reciprocal {δ : ℝ} (h : 0 < δ) (u : X0 w p)
    (hu : ∀ x, δ ≤ val u x) :
    ∃ v : X0 w p, (∀ x, val v x = (val u x)⁻¹) ∧ ‖v‖ ≤ δ⁻¹ + ‖u‖ / δ^2 := by
  let M := δ⁻¹ + ‖u‖ / δ^2
  have hp (x) := h.trans_le (hu x)
  have hv (x) : |(val u x)⁻¹| ≤ M := by
    rw [abs_of_pos (inv_pos.mpr (hp x))]
    have H := one_div_le_one_div_of_le h (hu x)
    rw [one_div,one_div] at H
    exact H.trans (le_add_of_nonneg_right (by positivity : 0 ≤ ‖u‖ / δ^2))
  have hd (x y) : |w x y * ((val u x)⁻¹ - (val u y)⁻¹)| ≤ M := by
    have hx := (hp x).ne'
    have hy := (hp y).ne'
    rw [show w x y * ((val u x)⁻¹ - (val u y)⁻¹) =
      -(w x y * (val u x - val u y)) / (val u x * val u y) by field_simp;ring,
      abs_div,abs_neg,abs_of_pos (mul_pos (hp x) (hp y))]
    have hh : δ^2 ≤ val u x * val u y := by
      rw [sq];exact mul_le_mul (hu x) (hu y) h.le (hp x).le
    exact (div_le_div₀ (norm_nonneg u) (del_le u x y) (by positivity) hh).trans
      (le_add_of_nonneg_left (by positivity : 0 ≤ δ⁻¹))
  let v := bundle w p (fun x => (val u x)⁻¹) M hv hd
    (fun x y e => congrArg Inv.inv (u.property x y e))
  exact ⟨v,fun _ => rfl,xle v (by positivity) hv hd⟩

def boundedMap {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : E →ₗ[ℝ] V)
    (C : ℝ) (h : ∀ x, ‖L x‖ ≤ C * ‖x‖) : E →L[ℝ] V :=
  L.mkContinuous C h

theorem bound_linear {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : K → K → ℝ) (u : E →L[ℝ] Field w V) (B : V →L[ℝ] ℝ) :
    ∃ L : E →L[ℝ] X0 w id, ∀ x t, val (L x) t = B ((u x).val.1 t) := by
  have b (x : E) (t : K) : |B ((u x).val.1 t)| ≤ ‖B‖ * ‖u x‖ :=
    (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (point_bound _ _) (norm_nonneg _))
  have c (x : E) (s t : K) :
      |w s t * (B ((u x).val.1 s) - B ((u x).val.1 t))| ≤ ‖B‖ * ‖u x‖ := by
    rw [← map_sub,← smul_eq_mul,← map_smul]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (diff_bound _ _ _) (norm_nonneg _))
  let m (x : E) := bundle w id (fun t => B ((u x).val.1 t)) _ (b x) (c x)
    (fun x y e => by rw [show x = y from e])
  let L : E →ₗ[ℝ] X0 w id :=
    { toFun := m
      map_add' := by
        intro x y
        apply xext
        intro t
        change B ((u (x+y)).val.1 t) = B ((u x).val.1 t) + B ((u y).val.1 t)
        rw [map_add u,← map_add B];rfl
      map_smul' := by
        intro a x
        apply xext
        intro t
        change B ((u (a • x)).val.1 t) = a • B ((u x).val.1 t)
        rw [map_smul u,← map_smul B];rfl }
  have hl (x : E) : ‖L x‖ ≤ ‖B‖ * ‖u‖ * ‖x‖ := by
    rw [mul_assoc]
    exact (xle (m x) (by positivity) (b x) (c x)).trans
      (mul_le_mul_of_nonneg_left (u.le_opNorm _) (norm_nonneg _))
  let R : E →L[ℝ] X0 w id := boundedMap (V:=X0 w id) (E:=E) L (‖B‖ * ‖u‖) hl
  exact ⟨R,fun _ _ => rfl⟩

#print axioms reciprocal
#print axioms bound_linear
end PolarVolumes.OpenPath
