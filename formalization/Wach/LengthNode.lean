import Wach.Length

noncomputable section
namespace Wach.Length
open Ideal
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
variable {π : R →ₐ[K] K} {u v : R}

structure Origin (π : R →ₐ[K] K) (u v : R) : Prop where
  units : ∀ r, π r ≠ 0 → IsUnit r
  ker : RingHom.ker π = span ({u,v} : Set R)
  reg : Regular u v

theorem Origin.left (o : Origin π u v) : π u = 0 := by
  rw [← RingHom.mem_ker, o.ker]
  exact subset_span (by simp)

theorem Origin.right (o : Origin π u v) : π v = 0 := by
  rw [← RingHom.mem_ker, o.ker]
  exact subset_span (by simp)

theorem Origin.simple (o : Origin π u v) : HasLength K u v 1 := lengthOne π o.ker

theorem Origin.change {x y : R} (o : Origin π u v) (a b c d : R)
    (hx : x = a*u + b*v) (hy : y = c*u + d*v) (hd : π (a*d-b*c) ≠ 0) : Origin π x y :=
  ⟨o.units, o.ker.trans (changeGenerators a b c d hx hy (o.units _ hd)).symm,
   o.reg.change a b c d hx hy (o.units _ hd)⟩

/-- At adjacent crossings N is a unit. The regular terms include the derivative of N. -/
theorem adjacent (o : Origin π u v) {a b N : R}
    (ha : π a ≠ 0) (hb : π b ≠ 0) (hn : π N ≠ 0) (h k : R) :
    HasLength K (v*(u*h-a*N)) (u*(v*k-b*N)) 1 := by
  apply Origin.simple (π := π)
  apply o.change 0 (u*h-a*N) (v*k-b*N) 0 (by ring) (by ring)
  simp [o.left, o.right, ha, hb, hn]

def adj (A C u v : R) := A*u+C*v

def f (A C q a u v h : R) := q*A*u-a*adj A C u v-u*adj A C u v*h

def g (A C q b u v k : R) := q*C*v-b*adj A C u v-v*adj A C u v*k

variable {A C q a b h k : R}

theorem node (o : Origin π u v) (hA : π A ≠ 0) (hC : π C ≠ 0)
    (ha : π a ≠ 0) (hb : π b ≠ 0) {n : ℕ}
    (fg : HasLength K (f A C q a u v h) (g A C q b u v k) n) :
    HasLength K (v*f A C q a u v h) (u*g A C q b u v k) (2+(1+n)) := by
  have uf : Origin π u (f A C q a u v h) := by
    apply o.change 1 0 (q*A-a*A-adj A C u v*h) (-a*C) (by ring)
      (by unfold f adj; ring)
    simp [ha,hC]
  have vg : Origin π v (g A C q b u v k) := by
    apply o.change 0 1 (-b*A) (q*C-b*C-adj A C u v*k) (by ring)
      (by unfold g adj; ring)
    simp [hb,hA]
  have vu : HasLength K v (u*g A C q b u v k) 2 :=
    (additivity o.reg vg.simple.symm o.simple).symm
  exact additivity (o.reg.symm.mul vg.reg)
    (additivity uf.reg fg.symm uf.simple).symm vu

theorem nonresonant (o : Origin π u v) (hA : π A ≠ 0) (hC : π C ≠ 0)
    (ha : π a ≠ 0) (hb : π b ≠ 0) (hq : π q ≠ 0) (hn : π q ≠ π a + π b)
    (h k : R) :
    HasLength K (v*f A C q a u v h) (u*g A C q b u v k) 4 := by
  apply node (n := 1) o hA hC ha hb
  apply Origin.simple (π := π)
  apply o.change (q*A-a*A-adj A C u v*h) (-a*C) (-b*A) (q*C-b*C-adj A C u v*k)
    (by unfold f adj; ring) (by unfold g adj; ring)
  simp only [adj, map_sub, map_add, map_mul, map_neg, o.left, o.right]
  convert mul_ne_zero (mul_ne_zero hA hC) (mul_ne_zero hq (sub_ne_zero.mpr hn)) using 1
  ring

theorem resonant (o : Origin π u v) (hA : π A ≠ 0) (hC : π C ≠ 0)
    (ha : π a ≠ 0) (hb : π b ≠ 0) (hq : π a + π b ≠ 0)
    (ht : π a*π C*π h+π b*π A*π k ≠ 0) :
    HasLength K (v*f A C (a+b) a u v h) (u*g A C (a+b) b u v k) 5 := by
  apply node (n := 2) o hA hC ha hb
  let F := f A C (a+b) a u v h
  let N := adj A C u v
  let E := u*h+v*k
  have nf : Origin π N F := by
    apply o.change A C (b*A-N*h) (-a*C) rfl (by unfold F f N adj; ring)
    simp only [N,adj, map_sub, map_add, map_mul, map_neg, o.left, o.right]
    convert neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hA hC) hq) using 1
    ring
  have ef : Origin π E F := by
    apply o.change h k (b*A-N*h) (-a*C) (by unfold E; ring) (by unfold F f N adj; ring)
    simp only [N,adj, map_sub, map_add, map_mul, map_neg, o.left, o.right]
    convert neg_ne_zero.mpr ht using 1
    ring
  have m := (additivity nf.reg ef.simple nf.simple).symm
  apply m.congr
  have e : N*E = -(g A C (a+b) b u v k + F) := by unfold F f g N adj E; ring
  rw [e, span_pair_neg, span_pair_add_left]
end Wach.Length