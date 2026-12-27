import Wach.QuarticChart
import Wach.QuarticRoots

/-! A sufficient principal open for four simple, valid solutions on the H chart.
The polar specialization at W proves this open meets the required chamber. -/

noncomputable section
namespace Wach.Quartic
set_option maxHeartbeats 900000
variable {K : Type*} [Field K] (q a b c d h i j : K)

theorem result [IsAlgClosed K] (ht : test q a b c d h i j ≠ 0) :
    (points q a b c d h i j).encard = 4 ∧
    ∀ s t, F q a b c d h i j s t = 0 → G q a b c d h i j s t = 0 →
      s ≠ 0 ∧ s ≠ 1 ∧ t ≠ 0 ∧ t ≠ 1 ∧ h+i*s+j*t ≠ 0 ∧ jac q a b c d h i j s t ≠ 0 := by
  obtain ⟨hq,_,_,_,_,hm,hi,hj,hA,_,_,_,_,_,hd⟩ := test_ok q a b c d h i j ht
  let L := pair q a b c d h i j
  have hl : L.Q.A ≠ 0 := by
    unfold L
    rw [leading]
    simp [hq,hm,hi,hj,hA]
  constructor
  · simpa only [points,L,f_eq,g_eq] using L.count hl hd (denominator q a b c d h i j ht)
  · intro s t hf hg
    obtain ⟨hs,hs',ht0,ht1,hh⟩ := units q a b c d h i j ht s t hf hg
    refine ⟨hs,hs',ht0,ht1,hh,?_⟩
    rw [← j_eq]
    rw [← f_eq] at hf
    rw [← g_eq] at hg
    exact L.simple hd s t hf hg

theorem noKernel (s t : K) (hj : jac q a b c d h i j s t ≠ 0) (x y : K)
    (hf : m q a b c d*i*(2*s-1)*x - ((a+b)*x*(h+i*s+j*t)+((a+b)*s-a)*(i*x+j*y)) = 0)
    (hg : m q a b c d*j*(2*t-1)*y - ((c+d)*y*(h+i*s+j*t)+((c+d)*t-c)*(i*x+j*y)) = 0) :
    x = 0 ∧ y = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show jac q a b c d h i j s t*x = 0 from ?_)).resolve_left hj
    unfold jac
    linear_combination (m q a b c d*j*(2*t-1)-(c+d)*(h+i*s+j*t)-((c+d)*t-c)*j) * hf +
      ((a+b)*s-a)*j * hg
  · apply (mul_eq_zero.mp (show jac q a b c d h i j s t*y = 0 from ?_)).resolve_left hj
    unfold jac
    linear_combination (m q a b c d*i*(2*s-1)-(a+b)*(h+i*s+j*t)-((a+b)*s-a)*i) * hg +
      ((c+d)*t-c)*i * hf

end Wach.Quartic
