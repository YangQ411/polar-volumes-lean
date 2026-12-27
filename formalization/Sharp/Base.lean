import RoundTwoPlus.Targets
noncomputable section
namespace Sharp
open RoundTwo.Gen

abbrev Label (m : ℕ) := Index m × Bool
abbrev Param (m : ℕ) (R : Type) := Label m → R
abbrev V (R : Type) := R × R
def iC (m : ℕ) : Index m := ⟨0,by omega⟩
def iO (m : ℕ) : Index m := ⟨1,by omega⟩
def iX (m : ℕ) : Index m := ⟨2,by omega⟩
def idx {m : ℕ} (i : Fin (m+1)) : Index m := ⟨i.val+2,by omega⟩
variable {m : ℕ} {R : Type}

def get (s : Param m R) (i : Index m) : V R := (s (i,false),s (i,true))
def flat (p : Index m → V R) : Param m R := fun j => if j.2 then (p j.1).2 else (p j.1).1

section
variable [CommRing R]

def det (v w : V R) : R := v.1*w.2-v.2*w.1
def act (b a c p : V R) : V R :=
  (a.1*p.1+c.1*p.2+b.1,a.2*p.1+c.2*p.2+b.2)
def xx (s : Param m R) (j : Index m) : R :=
  if j.val < 2 then 0 else if j.val = 2 then 1 else s (j,false)
def uu (s : Param m R) (j : Index m) : R := if j.val ≤ 2 then 0 else s (j,true)
def dx (s : Param m R) (i : Fin (m+1)) : R := xx s (σ m (idx i)) - xx s (idx i)
def prodX (s : Param m R) : R := ∏ i : Fin (m+1), dx s i
def point (s : Param m R) (j : Index m) : V R :=
  (xx s j, if j.val = 0 then 1 else if j.val = 1 then 0 else
    ((j.val-2 : ℕ) : R) + (m:R)*(xx s j-1)+prodX s * uu s j)
def moved (s : Param m R) (j : Index m) : V R :=
  act (get s (iC m)) (get s (iO m)) (get s (iX m)) (point s j)
def height (s : Param m R) (j : Index m) : R := det (moved s j) (moved s (σ m j))
def turn (p : Index m → V R) (i j k : Index m) : R :=
  det (p j - p i) (p k - p i)
def Regular (s : Param m R) : Prop :=
  prodX s ≠ 0 ∧ det (get s (iO m)) (get s (iX m)) ≠ 0 ∧
  (∀ j, height s j ≠ 0) ∧
  ∀ j, turn (moved s) j (σ m j) (σ m (σ m j)) ≠ 0
end

def row [Field R] (s : Param m R) (j : Index m) : V R :=
  (((moved s (σ m j)).2 - (moved s j).2) / height s j,
   ((moved s j).1 - (moved s (σ m j)).1) / height s j)
def generic (m : ℕ) : Param m (K m) := fun i => algebraMap (Params m) (K m) (MvPolynomial.X i)
def Strict (p : Index m → V ℤ) : Prop :=
  ∀ i j, j ≠ i → j ≠ σ m i → 0 < turn p i (σ m i) j
def Class (a : ℕ) (b s : Param m ℤ) : Prop := ∀ i, s i ≡ b i [ZMOD a]
end Sharp
