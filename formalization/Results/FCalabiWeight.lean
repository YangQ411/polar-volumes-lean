import Results.FCalabiProd
import Results.FCalabiSum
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

theorem b_pair (X Y : Fam (Fn U)) (b : Ix) :
    B b (pair m.G m.H X Y) =
      pair m.G m.H (m.cov b X) Y + pair m.G m.H X (anti b Y) := by
  rw [← m.star_pair,B_star,m.d_pair,star_add,m.star_pair,m.star_pair,add_comm]

def posD (r : Fn U) (a : Ix) : Fam (Fn U) :=
  r • m.cov a m.Γ + (2 * D a r) • m.Γ

def posB (r : Fn U) (b : Ix) : Fam (Fn U) :=
  r • anti b m.Γ + (2 * B b r) • m.Γ

theorem mixed_energy (r : Fn U) (hr : star r = r) (a b : Ix) :
    D a (B b (r * r * energy m.G m.H m.Γ)) =
      r*r * (pair m.G m.H (anti a (m.cov b m.Γ)) m.Γ +
        pair m.G m.H m.Γ (m.cov a (anti b m.Γ))) +
      pair m.G m.H (m.posD r b) (m.posD r a) +
      pair m.G m.H (m.posB r a) (m.posB r b) +
      (2*r*D a (B b r) - 6 * D a r * B b r) * energy m.G m.H m.Γ := by
  have hd (x y : Fn U) : D a (x*y) = D a x * y + x * D a y := wir_mul a _ x y
  have hb (x y : Fn U) : B b (x*y) = B b x * y + x * B b y := wir_mul b _ x y
  have hs (i : Ix) : star (D i r) = B i r := by rw [← B_star,hr]
  have ht (i : Ix) : star (B i r) = D i r := by rw [← D_star,hr]
  simp only [energy,hd,hb,map_add,m.d_pair,m.b_pair,posD,posB,m.pair_first,m.pair_plus,
    m.pair_smul,star_mul,hr,hs,ht,star_ofNat]
  ring

def cost (r : Fn U) :=
  ∑ a, ∑ b, m.H a b * (2 * r * D a (B b r) - 6 * D a r * B b r)
end Metric
end PolarVolumes.LocalLift.Calabi
