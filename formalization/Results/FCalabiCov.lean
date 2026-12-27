import Results.FCalabiRicci
import Results.FCalabiPair
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}
namespace Metric
variable (m : Metric U)

def cov (a : Ix) (X : Fam (Fn U)) : Fam (Fn U) :=
  fun i => dm a (X i) + m.Γ a * X i - X i * m.Γ a - ∑ p, m.Γ a p i • X p

def anti (b : Ix) (X : Fam (Fn U)) : Fam (Fn U) :=
  fun i => bm b (X i)

theorem swap_R (a b i : Ix) :
    m.cov a (anti b m.Γ) i =
      dm i (m.R a b) + m.Γ i * m.R a b - m.R a b * m.Γ i -
      ∑ p, m.Γ i p a • m.R p b := by
  have h := congrArg (bm b) (m.flat a i)
  rw [show bm b (dm a (m.Γ i)) = dm a (bm b (m.Γ i)) from md_comm _ _ _ _ _,
    map_sub,map_add,show bm b (dm i (m.Γ a)) = dm i (bm b (m.Γ a)) from md_comm _ _ _ _ _,
    show bm b (m.Γ i * m.Γ a) = _ from md_mul b _ _ _,
    show bm b (m.Γ a * m.Γ i) = _ from md_mul b _ _ _] at h
  simp only [cov,anti,R,h,m.torsion a _ i]
  abel

theorem comm_cov (a b i : Ix) :
    anti b (m.cov a m.Γ) i = m.cov a (anti b m.Γ) i +
      m.R a b * m.Γ i - m.Γ i * m.R a b - ∑ p, m.R a b p i • m.Γ p := by
  simp only [anti,cov,R,bm,dm,map_add,map_sub,map_sum,md_mul,md_smul,Finset.sum_add_distrib,
    md_comm b a Complex.I (-Complex.I)]
  simp only [md_apply]
  abel

theorem rule (i : Ix) (V : Ix → Ix → Mat U) :
    dm i (m.avg V) = m.avg (fun a b => dm i (V a b) -
      ∑ p, m.Γ i p a • V p b) := by
  have ht (b : Ix) :
      ∑ a, D i (m.H a b) • V a b =
        -∑ a, m.H a b • ∑ p, m.Γ i p a • V p b := by
    have hd (a : Ix) : D i (m.H a b) = -∑ p, m.Γ i a p * m.H p b :=
      congrArg (fun M : Mat U => M a b) (m.dH i)
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm (f:=fun a p => m.H a b • (m.Γ i p a • V p b))]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have hl (x y : Ix → Fn U) (Z : Mat U) :
        (-(∑ p, x p * y p)) • Z = -(∑ p, y p • x p • Z) := by
      apply Matrix.ext
      intro j k
      simp only [Ix,Fin.sum_univ_two,Matrix.smul_apply,Matrix.neg_apply,
        Matrix.add_apply,smul_eq_mul]
      ring
    exact (congrArg (fun v : Fn U => v • V a b) (hd a)).trans
      (hl (fun p => m.Γ i a p) (fun p => m.H p b) _)
  unfold avg
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun a b => m.H a b • (dm i (V a b) - _))]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [dm,md_smul,Finset.sum_add_distrib,smul_sub,Finset.sum_sub_distrib]
  rw [show (∑ a, wir i (-Complex.I) (m.H a b) • V a b) = _ from ht b]
  abel

end Metric
end PolarVolumes.LocalLift.Calabi
