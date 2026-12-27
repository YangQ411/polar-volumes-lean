import Extremal.Basis
noncomputable section
open Set MeasureTheory PolarVolumes.Area RoundTwo P3A P2B Geo Module Matrix
open scoped ENNReal Real Matrix
namespace Extremal
set_option maxHeartbeats 1700000
set_option maxRecDepth 2400
variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
  {m : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}

theorem dot_coords (v : P6.Dual) (x : E 3) : x ⬝ᵥ coords v = v x := by
  have e : x = ∑ i, x i • Pi.single i (1:ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [e,map_sum]
  simp [dotProduct,Geo.coords]

def dual (y : E 3) : P6.Dual where
  toFun v := v ⬝ᵥ y
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _
  cont := by simp only [dotProduct]; fun_prop

@[simp] theorem coords_dual (y : E 3) : coords (dual y) = y := by
  funext i
  change (Pi.single i (1:ℝ)) ⬝ᵥ y = _
  simp

structure SliceFrame (L : P6.Dual) where
  Q : Mat ℚ
  reg : (liftQ Q).det ≠ 0
  level : (liftQ Q).mulVec (coords L) = ![0,0,1]

variable {L : P6.Dual}

theorem make_frame (g : Polyhedral m b W) (hl : ∀ u ∈ W, L (ivec u) = 1) :
    Nonempty (SliceFrame L) := by
  obtain ⟨_,u,h,li⟩ := three g
  refine ⟨⟨rows u, unit_rows u li, ?_⟩⟩
  have eq : liftQ (rows u) = of ![ivec (u 0) - ivec (u 2), ivec (u 1) - ivec (u 2),ivec (u 2)] := by
    ext i j
    fin_cases i <;> simp [liftQ,rows,ivec]
  rw [eq]
  funext i
  fin_cases i
  · change (ivec (u 0) - ivec (u 2)) ⬝ᵥ Geo.coords L = 0
    rw [dot_coords,map_sub,hl _ (h _),hl _ (h _),sub_self]
  · change (ivec (u 1) - ivec (u 2)) ⬝ᵥ Geo.coords L = 0
    rw [dot_coords,map_sub,hl _ (h _),hl _ (h _),sub_self]
  · exact (dot_coords L _).trans (hl _ (h 2))

namespace SliceFrame
variable (a : SliceFrame L)
abbrev A := liftQ a.Q

def comp (v : E 3) : E 3 := vecMul v a.A⁻¹
def pt (v : E 3) : Plane := ![a.comp v 0,a.comp v 1]
def dir (x : Plane) : E 3 := vecMul ![3*x 0,3*x 1,3] a.A
def moment (v : P6.Dual) : FC.Moment :=
  let y := a.A.mulVec (coords v)
  (![y 0,y 1], y 2)

theorem rationalDet : a.A.det = (a.Q.det : ℝ) := ((algebraMap ℚ ℝ).map_det a.Q).symm

theorem invQ : a.A⁻¹ = liftQ (a.Q⁻¹) := by
  have hq : a.Q.det ≠ 0 := fun h => a.reg (by change a.A.det = 0; rw [a.rationalDet,h];norm_num)
  have h : a.A * liftQ (a.Q⁻¹) = 1 := by
    unfold A liftQ
    rw [← map_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hq),map_one]
  exact inv_eq_right_inv h

theorem ratPoint (n : Z 3) : Polygon.RationalPoint (a.pt (ivec n)) := by
  intro i
  have rat (j : Fin 3) : ∃ q : ℚ, (q : ℝ) = a.comp (ivec n) j := by
    refine ⟨∑ k, (n k : ℚ) * (a.Q⁻¹) k j,?_⟩
    rw [comp, a.invQ]
    simp [vecMul,dotProduct,ivec,liftQ]
  fin_cases i
  · exact rat 0
  · exact rat 1

theorem pairing (u : E 3) (v : P6.Dual) :
    a.comp u ⬝ᵥ a.A.mulVec (coords v) = v u := by
  rw [comp, dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr a.reg),
    vecMul_one, dot_coords]

theorem charge (u : E 3) : a.comp u 2 = L u := by
  have e := a.pairing u L
  unfold A at e
  rw [a.level] at e
  simpa [dotProduct,Fin.sum_univ_succ] using e

theorem value (u : E 3) (v : P6.Dual) :
    v u = dot (a.pt u) (a.moment v).1 + L u * (a.moment v).2 := by
  rw [← a.pairing u v, ← a.charge]
  simp [dotProduct,Fin.sum_univ_succ,pt,moment,dot,add_assoc]

theorem eval_dir (x : Plane) (v : P6.Dual) : v (a.dir x) = 3 * FC.height x (a.moment v) := by
  rw [← dot_coords,dir,← dotProduct_mulVec]
  simp [FC.height,dot,dotProduct,Fin.sum_univ_succ,moment]
  ring

theorem charge_dir (x : Plane) : L (a.dir x) = 3 := by
  rw [a.eval_dir]
  simp [moment,A,a.level,FC.height,dot]

theorem reconstruct (hb : L b = 3) : a.dir ((3:ℝ)⁻¹ • a.pt b) = b := by
  have e : ![3 * ((3:ℝ)⁻¹ • a.pt b) 0,3 * ((3:ℝ)⁻¹ • a.pt b) 1,3] = a.comp b := by
    funext i
    fin_cases i <;> simp [pt,a.charge,hb]
  rw [dir,e,comp,vecMul_vecMul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr a.reg),vecMul_one]

end SliceFrame
end Extremal
