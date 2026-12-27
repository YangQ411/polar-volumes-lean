import Results.FCalabiField
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}

abbrev Sq (R : Type) := Matrix Ix Ix R
abbrev Fam (R : Type) := Ix → Sq R
variable {R : Type} [CommRing R] [StarRing R]

def pair (G H : Sq R) (X Y : Fam R) : R :=
  ∑ i, ∑ j, H i j * ((X j)ᴴ * G * Y i * H).trace

def energy (G H : Sq R) (X : Fam R) := pair G H X X

def frameSq (G H : Sq R) (X : Ix → Fam R) : R :=
  ∑ a, ∑ b, H a b * pair G H (X b) (X a)

def dualSq (G H : Sq R) (X : Ix → Fam R) : R :=
  ∑ a, ∑ b, H a b * pair G H (X a) (X b)

def traceGain (G H : Sq R) (X : Fam R) : R :=
  ∑ a, ∑ b, H a b * ((X b)ᴴ * G * X a).trace

def forcing (H P : Sq R) (Q X : Fam R) : Fam R :=
  fun i => H * Q i - H * P * X i

def correction (H P : Sq R) (Q X : Fam R) : Fam R :=
  fun i => forcing H P Q X i + H * P * X i - X i * (H * P) -
    ∑ p, (H * P) p i • X p

def lower (G H P : Sq R) (Q X : Fam R) : R :=
  pair G H (correction H P Q X) X + pair G H X (forcing H P Q X)

end PolarVolumes.LocalLift.Calabi
