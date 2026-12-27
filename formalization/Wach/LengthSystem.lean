import Wach.LengthPlane
noncomputable section
namespace Wach.Length

/-- A=N up to constant scaling. In the coordinates u,v of the two incident slacks,
the other two slacks are t+e*u+f*v, w+p*u+r*v and N=n+A*u+C*v. -/
structure System (K : Type*) where
  n : K
  A : K
  C : K
  t : K
  e : K
  f : K
  w : K
  p : K
  r : K
  q : K
  a : K
  b : K
  c : K
  d : K

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
variable {π : R →ₐ[K] K} {u v : R}

theorem HasLength.scale {x y z : R} {n : ℕ} (h : HasLength K x y n)
    (hz : IsUnit z) : HasLength K (z*x) (z*y) n := by
  exact h.congr (changeGenerators z 0 0 z (by ring) (by ring)
    (by simpa using hz.mul hz)).symm

namespace System
variable (S : System K)
local notation "ι" => algebraMap K R

def T (u v : R) := ι S.t + ι S.e*u + ι S.f*v
def W (u v : R) := ι S.w + ι S.p*u + ι S.r*v
def N (u v : R) := ι S.n + ι S.A*u + ι S.C*v
def D' (u v : R) := S.T u v * S.W u v
def B₁ (u v : R) := ι S.c*ι S.e*S.W u v+ι S.d*ι S.p*S.T u v
def B₂ (u v : R) := ι S.c*ι S.f*S.W u v+ι S.d*ι S.r*S.T u v

def gu (u v : R) := v*(u*(ι S.q*ι S.A*S.D' u v-S.N u v*S.B₁ u v)-ι S.a*S.N u v*S.D' u v)
def gv (u v : R) := u*(v*(ι S.q*ι S.C*S.D' u v-S.N u v*S.B₂ u v)-ι S.b*S.N u v*S.D' u v)

def test := S.a*S.C*(S.c*S.e*S.w+S.d*S.p*S.t)+S.b*S.A*(S.c*S.f*S.w+S.d*S.r*S.t)

def lengthAtZero (l : ℕ) : Prop :=
  let x := germ K (MvPolynomial.X 0)
  let y := germ K (MvPolynomial.X 1)
  HasLength K (S.gu x y) (S.gv x y) l

theorem evalD (o : Origin π u v) : π (S.D' u v) = S.t*S.w := by
  simp [D',T,W,o.left,o.right]

theorem adjacentAt (o : Origin π u v) (hn : S.n ≠ 0)
    (ht : S.t ≠ 0) (hw : S.w ≠ 0) (ha : S.a ≠ 0) (hb : S.b ≠ 0) :
    HasLength K (S.gu u v) (S.gv u v) 1 := by
  have ne : π (S.N u v*S.D' u v) ≠ 0 := by
    rw [map_mul, S.evalD o]
    simp [N,o.left,o.right,hn,ht,hw]
  unfold gu gv
  rw [mul_assoc (ι S.a), mul_assoc (ι S.b)]
  exact Length.adjacent o (by simpa using ha) (by simpa using hb) ne _ _

private theorem clear {a q A C B D z : R} (hz : z*D = 1) :
    D*(v*Length.f A C q a u v (B*z)) =
    v*(u*(q*A*D-adj A C u v*B)-a*adj A C u v*D) := by
  unfold Length.f
  linear_combination -v*u*adj A C u v*B*hz

private theorem clear' {b q A C B D z : R} (hz : z*D = 1) :
    D*(u*Length.g A C q b u v (B*z)) =
    u*(v*(q*C*D-adj A C u v*B)-b*adj A C u v*D) := by
  unfold Length.g
  linear_combination -u*v*adj A C u v*B*hz

theorem oppositeAt (o : Origin π u v) (hn : S.n = 0)
    (ht : S.t ≠ 0) (hw : S.w ≠ 0) (ha : S.a ≠ 0) (hb : S.b ≠ 0)
    (hA : S.A ≠ 0) (hC : S.C ≠ 0) (hq : S.q ≠ 0) :
    (S.q ≠ S.a+S.b → HasLength K (S.gu u v) (S.gv u v) 4) ∧
    (S.q = S.a+S.b → S.test ≠ 0 → HasLength K (S.gu u v) (S.gv u v) 5) := by
  have hd : IsUnit (S.D' u v) := o.units _ (by rw [S.evalD o]; exact mul_ne_zero ht hw)
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv'.mp hd
  have hn' : S.N u v = adj (ι S.A) (ι S.C) u v := by simp [N,hn,adj]
  unfold gu gv
  rw [hn', ← clear hz, ← clear' hz]
  constructor
  · intro h
    apply HasLength.scale _ hd
    apply nonresonant o <;> simp [hA,hC,ha,hb,hq,h]
  · intro h hs
    rw [h,map_add]
    apply HasLength.scale _ hd
    apply resonant o
    · simpa using hA
    · simpa using hC
    · simpa using ha
    · simpa using hb
    · simpa [h] using hq
    · have hzn : π z ≠ 0 := by
        have hz' := congrArg π hz
        rw [map_mul, map_one] at hz'
        exact left_ne_zero_of_mul_eq_one hz'
      simp [B₁,B₂,W,T,o.left,o.right]
      unfold test at hs
      convert mul_ne_zero hs hzn using 1
      ring

theorem adjacent (hn : S.n ≠ 0) (ht : S.t ≠ 0) (hw : S.w ≠ 0)
    (ha : S.a ≠ 0) (hb : S.b ≠ 0) : S.lengthAtZero 1 :=
  S.adjacentAt (origin K) hn ht hw ha hb

theorem opposite (hn : S.n = 0) (ht : S.t ≠ 0) (hw : S.w ≠ 0)
    (ha : S.a ≠ 0) (hb : S.b ≠ 0) (hA : S.A ≠ 0) (hC : S.C ≠ 0) (hq : S.q ≠ 0) :
    (S.q ≠ S.a+S.b → S.lengthAtZero 4) ∧
    (S.q = S.a+S.b → S.test ≠ 0 → S.lengthAtZero 5) :=
  S.oppositeAt (origin K) hn ht hw ha hb hA hC hq

end System
end Wach.Length