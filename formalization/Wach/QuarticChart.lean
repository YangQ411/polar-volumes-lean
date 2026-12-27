import Wach.QuarticBase

/-! Two-equation chart for arbitrary residues. -/
noncomputable section
namespace Wach.Quartic
set_option maxHeartbeats 800000

section Ring
variable {K : Type*} [CommRing K] (q a b c d h i j : K)

def m := a+b+c+d-q
def F (s t : K) := m q a b c d*i*s*(s-1) - ((a+b)*s-a)*(h+i*s+j*t)
def G (s t : K) := m q a b c d*j*t*(t-1) - ((c+d)*t-c)*(h+i*s+j*t)

def points := {z : K × K | F q a b c d h i j z.1 z.2 = 0 ∧ G q a b c d h i j z.1 z.2 = 0}

def pair : Pair K where
  p₂ := (m q a b c d-(a+b))*i
  p₁ := a*i - m q a b c d*i - (a+b)*h
  p₀ := a*h
  r₁ := j*(a+b)
  r₀ := -j*a
  u := (m q a b c d-(c+d))*j
  v₁ := -(c+d)*i
  v₀ := c*j - m q a b c d*j - (c+d)*h
  w₁ := c*i
  w₀ := c*h

def jac (s t : K) :=
  (m q a b c d*i*(2*s-1) - (a+b)*(h+i*s+j*t) - ((a+b)*s-a)*i) *
    (m q a b c d*j*(2*t-1) - (c+d)*(h+i*s+j*t) - ((c+d)*t-c)*j) -
  ( -((a+b)*s-a)*j) * ( -((c+d)*t-c)*i)

theorem f_eq (s t : K) : (pair q a b c d h i j).f s t = F q a b c d h i j s t := by
  simp only [pair,Pair.f,Pair.P,Pair.R,F]
  ring

theorem g_eq (s t : K) : (pair q a b c d h i j).g s t = G q a b c d h i j s t := by
  simp only [pair,Pair.g,Pair.V,Pair.W,G]
  ring

theorem j_eq (s t : K) : (pair q a b c d h i j).J s t = jac q a b c d h i j s t := by
  simp only [pair,Pair.J,Pair.V,Pair.R,jac]
  ring

theorem leading : (pair q a b c d h i j).Q.A = -q*m q a b c d*j*(m q a b c d-(a+b))*i^2 := by
  simp only [pair,Pair.Q,m]
  ring

def test :=
  q*a*b*c*d*m q a b c d*i*j*(m q a b c d-(a+b))*(m q a b c d-(c+d)) *
  h*(h+i)*(h+j)*(h+i+j) * (pair q a b c d h i j).Q.disc

theorem map_test {L : Type*} [CommRing L] (φ : K →+* L) :
    φ (test q a b c d h i j) = test (φ q) (φ a) (φ b) (φ c) (φ d) (φ h) (φ i) (φ j) := by
  simp only [test,Coeff.disc,Pair.Q,pair,m,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat]

end Ring

variable {K : Type*} [Field K] (q a b c d h i j : K)
theorem test_ok (ht : test q a b c d h i j ≠ 0) :
    q ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ m q a b c d ≠ 0 ∧ i ≠ 0 ∧ j ≠ 0 ∧
    m q a b c d-(a+b) ≠ 0 ∧ m q a b c d-(c+d) ≠ 0 ∧
    h ≠ 0 ∧ h+i ≠ 0 ∧ h+j ≠ 0 ∧ h+i+j ≠ 0 ∧ (pair q a b c d h i j).Q.disc ≠ 0 := by
  simpa only [test,ne_eq,mul_eq_zero,not_or,and_assoc] using ht

theorem denominator (ht : test q a b c d h i j ≠ 0) (s : K)
    (hs : (pair q a b c d h i j).Q.value s = 0) : (pair q a b c d h i j).R s ≠ 0 := by
  intro hr
  obtain ⟨_,ha,hb,_,_,hm,hi,hj,_,hB,_⟩ := test_ok q a b c d h i j ht
  let L := pair q a b c d h i j
  have hu : L.u ≠ 0 := mul_ne_zero hB hj
  rw [Pair.eval,hr,mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,add_zero] at hs
  change L.u * (L.P s)^2 = 0 at hs
  have hp : L.P s = 0 := by simpa [hu] using hs
  have hz : (a+b)*s-a = 0 := by
    apply (mul_eq_zero.mp (show j*((a+b)*s-a) = 0 from ?_)).resolve_left hj
    simp only [Pair.R,pair] at hr
    linear_combination hr
  have hf : F q a b c d h i j s 0 = 0 := by
    rw [← f_eq,Pair.f,mul_zero,sub_zero]
    exact hp
  rw [F,hz,zero_mul,sub_zero] at hf
  simp only [mul_eq_zero,hm,hi,false_or,sub_eq_zero] at hf
  rcases hf with rfl | rfl
  · simp [ha] at hz
  · simp [hb] at hz

theorem units (ht : test q a b c d h i j ≠ 0) (s t : K)
    (hf : F q a b c d h i j s t = 0) (hg : G q a b c d h i j s t = 0) :
    s ≠ 0 ∧ s ≠ 1 ∧ t ≠ 0 ∧ t ≠ 1 ∧ h+i*s+j*t ≠ 0 := by
  obtain ⟨_,ha,hb,hc,hd,hm,hi,hj,_,_,h0,h1,h2,h3,_⟩ := test_ok q a b c d h i j ht
  have hh : h+i*s+j*t ≠ 0 := by
    intro hh
    simp only [F,G,hh,mul_zero,sub_zero,mul_eq_zero,hm,hi,hj,false_or,sub_eq_zero] at hf hg
    rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> simp [h0,h1,h2,h3] at hh
  refine ⟨?_,?_,?_,?_,hh⟩
  · rintro rfl
    simp [F,ha] at hf
    exact hh (by simpa using hf)
  · rintro rfl
    simp [F,hb] at hf
    exact hh (by simpa using hf)
  · rintro rfl
    simp [G,hc] at hg
    exact hh (by simpa using hg)
  · rintro rfl
    simp [G,hd] at hg
    exact hh (by simpa using hg)

theorem witness (K : Type*) [Field K] [CharZero K] :
    test (1 : K) 1 1 1 1 (4/40) (1/40) (-3/40) ≠ 0 := by
  norm_num [test,Coeff.disc,Pair.Q,pair,m]

end Wach.Quartic
