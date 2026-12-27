import Wach.R15_IMAGE
import Mathlib.Tactic.Positivity

noncomputable section
namespace Wach.Chamber
open Table
variable (a b c d : ℝ)

def polygon : Frame ℝ 4 where
  v := ![(0,0),(d/(a+d),0),(b/(a+b),a/(a+b)),(0,c/(b+c))]
  w := ![(1,0),(0,1),(-(a+d),b-d),(a-c,-(b+c))]
  c := ![0,0,d,c]
  sense := 1

def weights (c d : ℝ) : Cells ℝ := ![1,1,c+d,c+d]
def point (x : Pt ℝ) : Cells ℝ := fun i => (polygon a b c d).slack x i / weights c d i
def fiber (z : Cells ℝ) := total z=1 ∧ a*z 0+c*z 2=b*z 1+d*z 3

theorem slack_map (hc : 0 < c) (hd : 0 < d) (z : Cells ℝ) :
    fiber a b c d z ↔ z = point a b c d (z 0,z 1) := by
  unfold fiber
  rw [sum4]
  have hcd := (add_pos hc hd).ne'
  constructor
  · rintro ⟨h,g⟩
    funext i
    fin_cases i <;> simp [point,polygon,Frame.slack,dot,weights] <;> field_simp
    · linear_combination d*h+g
    · linear_combination c*h-g
  · intro he
    rw [he]
    simp [point,polygon,Frame.slack,dot,weights]
    constructor <;> field_simp <;> ring

theorem genuine (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    (polygon a b c d).Genuine := by
  have hac := (add_pos ha hb).ne'
  have had := (add_pos ha hd).ne'
  have hbc := (add_pos hb hc).ne'
  refine ⟨by decide,Or.inl rfl,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [polygon,Frame.slack,dot] <;>
      first | constructor <;> field_simp <;> ring | field_simp <;> ring
  · intro i j hij hji
    fin_cases i <;> fin_cases j <;>
      first
      | exact False.elim (hij rfl)
      | exact False.elim (hji rfl)
      | norm_num [polygon,Frame.slack,dot] <;> first | positivity | field_simp <;> ring_nf <;> positivity
  · intro i
    fin_cases i <;> norm_num [Frame.k,polygon,det] <;> nlinarith [mul_pos (add_pos ha hb) (add_pos hc hd)]

theorem nonparallel (ha : a ≠ c) (hb : b ≠ d) :
    ¬(polygon a b c d).hasParallel := by
  simp [Frame.hasParallel,polygon,det,sub_eq_zero,Ne.symm ha,hb]

end Wach.Chamber
