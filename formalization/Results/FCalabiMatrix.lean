import Results.FCalabiWir
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}

abbrev Mat (U : Patch) := Matrix Ix Ix (Fn U)

def md (i : Ix) (z : ℂ) : Mat U →+ Mat U :=
  AddMonoidHom.mk' (fun A => A.map (wir i z)) (by intro A B; ext j k; simp)
abbrev dm (i : Ix) : Mat U →+ Mat U := md i (-Complex.I)
abbrev bm (i : Ix) : Mat U →+ Mat U := md i Complex.I

theorem md_apply (i : Ix) (z : ℂ) (A : Mat U) (j k : Ix) :
    md i z A j k = wir i z (A j k) := rfl

theorem md_mul (i : Ix) (z : ℂ) (A C : Mat U) :
    md i z (A*C) = md i z A * C + A * md i z C := by
  ext j k
  simp only [md_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,wir_mul,Finset.sum_add_distrib]

theorem md_one (i : Ix) (z : ℂ) : md i z (1:Mat U) = 0 := by
  have h := md_mul i z (1:Mat U) 1
  simp at h
  exact h

theorem md_comm (i j : Ix) (z w : ℂ) (A : Mat U) :
    md i z (md j w A) = md j w (md i z A) := by
  apply Matrix.ext
  intro a b
  exact wir_comm i j z w (A a b)

theorem md_smul (i : Ix) (z : ℂ) (u : Fn U) (A : Mat U) :
    md i z (u • A) = wir i z u • A + u • md i z A := by
  apply Matrix.ext
  intro a b
  exact wir_mul i z u (A a b)

theorem md_inv (i : Ix) (z : ℂ) {G H : Mat U} (hg : G*H = 1) (hh : H*G = 1) :
    md i z H = -(H * md i z G * H) := by
  have h := congrArg (fun M : Mat U => H * md i z M) hg
  rw [md_one, md_mul, Matrix.mul_zero,Matrix.mul_add,← Matrix.mul_assoc H G,hh,Matrix.one_mul] at h
  rw [← Matrix.mul_assoc,add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

structure Metric (U : Patch) where
  G : Mat U
  H : Mat U
  gh : G * H = 1
  hg : H * G = 1
  sym : Gᴴ = G
  pot : ∀ i j k, D i (G j k) = D k (G j i)

namespace Metric
variable (m : Metric U)

def Γ (i : Ix) := m.H * dm i m.G
def R (i j : Ix) := bm j (m.Γ i)
def P : Mat U := Matrix.of fun j i => (m.R i j).trace

theorem dG (i : Ix) : dm i m.G = m.G * m.Γ i := by
  rw [Γ,← Matrix.mul_assoc,m.gh,Matrix.one_mul]

theorem dH (i : Ix) : dm i m.H = -(m.Γ i * m.H) := md_inv i _ m.gh m.hg

theorem torsion (i j k : Ix) : m.Γ i j k = m.Γ k j i := by
  simp only [Γ,Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun a _ => congrArg _ (m.pot i a k))

theorem flat (a i : Ix) :
    dm a (m.Γ i) = dm i (m.Γ a) + m.Γ i * m.Γ a - m.Γ a * m.Γ i := by
  have h (a i : Ix) : dm a (m.Γ i) = -(m.Γ a * m.Γ i) + m.H * dm a (dm i m.G) := by
    conv_lhs => rw [Γ,dm,md_mul]
    rw [show md a (-Complex.I) m.H = _ from m.dH a, Matrix.neg_mul, Matrix.mul_assoc]
    rfl
  rw [h a i,h i a,dm,md_comm a i]
  abel

end Metric
end PolarVolumes.LocalLift.Calabi
