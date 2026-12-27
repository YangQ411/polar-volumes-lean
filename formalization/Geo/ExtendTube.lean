import Geo.ExtendTor

noncomputable section
open P3 P3A P2B Set Filter Topology Module
open scoped Manifold ContDiff

namespace Geo.Extend
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000

abbrev sideDisk := E 2 × ℂ
def rot0 (_ : Unit) (v : E 3) := v
def rot1 (t : Circle) (v : sideDisk) : sideDisk := (v.1,(t:ℂ)*v.2)

theorem rot_dist (t : Circle) (v : sideDisk) : dist (rot1 t v) 0 = dist v 0 := by
  simp [dist_zero_right,rot1,Prod.norm_def]

variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
  [IsManifold 𝓘(ℝ,V) ∞ X] {d : Base X V} {e : OpenPartialHomeomorph X V}

theorem freeLocal (he : Good d.p e) (hc : d.A.c d.p = chartAt V d.p)
    (hs : Smooth2 X V) (F : (E 3 × E 3) ≃L[ℝ] V)
    (hF : ∀ x y, F (x,y) = d.v x + (-Complex.I) • d.v y) :
    IsLocalDiffeomorphAt freeModel 𝓘(ℝ,V) ∞
      (P4.extend S0 (disk (slice F) e)) (1,0) := by
  apply localOrbit (I:=torModel) S0 he hc (free_motion hs) _ F id _ free_paths
  · simp [finrank_prod]
  · intro x y
    simp [slice_eq,hF]

theorem sideLocal (he : Good d.p e) (hc : d.A.c d.p = chartAt V d.p)
    (hs : Smooth2 X V) (B : SideSplit d.H d.K)
    (F : (E 2 × sideDisk) ≃L[ℝ] V) (W : ℂ ≃L[ℂ] d.W)
    (hF : ∀ x y z, F (x,y,z) = d.v (B.A (0,x)) + (-Complex.I) • d.v (B.A (0,y)) + (W z : V)) :
    IsLocalDiffeomorphAt sideModel 𝓘(ℝ,V) ∞
      (P4.extend (S1 B) (disk (slice F) e)) (1,0) := by
  apply localOrbit (I:=tmodel) (S1 B) he hc (side_motion B hs) _ F
    (fun x => B.A (0,x)) _ (side_paths B)
  · simp [finrank_prod]
  · rintro x ⟨y,z⟩
    rw [slice_eq,hF,hF]
    simp [show B.A (0,0) = 0 from map_zero B.A,add_assoc]

theorem side_rotate (B : SideSplit d.H d.K) (F : (E 2 × sideDisk) ≃L[ℝ] V)
    (rot : ∀ (k : d.H) x y z, jet d.A d.p k.val (F (x,y,z)) = F (x,y,(B.e k : ℂ)*z))
    (ha : ∀ k : d.H, ∀ y ∈ e.source, k.val • y ∈ e.source ∧
        e (k.val • y) = jet d.A d.p k.val (e y))
    (t : Circle) (v : sideDisk) (hv : slice F v ∈ e.target) :
    disk (slice F) e (rot1 t v) = (S1 B).symm (1,t) • disk (slice F) e v := by
  have hh := ha (B.e.symm t) _ (e.map_target hv)
  rw [e.right_inv hv,slice_eq,rot,B.e.apply_symm_apply] at hh
  rw [side_snd]
  exact (congrArg e.symm hh.2.symm).trans (e.left_inv hh.1)

variable [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]

theorem freeTube (he : Good d.p e) (hc : d.A.c d.p = chartAt V d.p)
    (hs : Smooth2 X V) (ht : ∀ g : T, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fun x : X => g • x))
    (hfree : d.H = ⊥) (F : (E 3 × E 3) ≃L[ℝ] V)
    (hF : ∀ x y, F (x,y) = d.v x + (-Complex.I) • d.v y) :
    ∃ r : ℝ, ∃ Φ : PartialDiffeomorph freeModel 𝓘(ℝ,V) (P6.Tor × E 3) X ∞,
      P4.IsTube S0 (disk (slice F) e) rot0 0 r Φ ∧
      MapsTo (slice F) (Metric.ball 0 r) e.target := by
  obtain ⟨R,hR,hm⟩ := near (slice F) he
  have hstab (g : T) (hg : g • disk (slice F) e 0 = disk (slice F) e 0) :
      (S0 g).1 = 1 := by
    rw [disk_zero _ he] at hg
    change g ∈ d.H at hg
    rw [hfree,Subgroup.mem_bot] at hg
    rw [hg,map_one]; rfl
  have heq (t : Unit) (v : E 3) (_ : v ∈ Metric.ball 0 R) :
      disk (slice F) e (rot0 t v) = S0.symm (1,t) • disk (slice F) e v := by
    change _ = S0.symm 1 • _
    rw [map_one,one_smul]; rfl
  obtain ⟨r,hr,Φ,hΦ⟩ := P4.tube (I:=torModel) S0 _ hR rot0 (fun _ _ => rfl) heq hstab ht
    (freeLocal he hc hs F hF)
  exact ⟨r,Φ,hΦ,fun _ h => hm (Metric.ball_subset_ball hr h)⟩

theorem sideTube (he : Good d.p e) (hc : d.A.c d.p = chartAt V d.p)
    (hs : Smooth2 X V) (ht : ∀ g : T, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fun x : X => g • x))
    (B : SideSplit d.H d.K) (F : (E 2 × sideDisk) ≃L[ℝ] V) (W : ℂ ≃L[ℂ] d.W)
    (hF : ∀ x y z, F (x,y,z) = d.v (B.A (0,x)) + (-Complex.I) • d.v (B.A (0,y)) + (W z : V))
    (rot : ∀ (k : d.H) x y z, jet d.A d.p k.val (F (x,y,z)) = F (x,y,(B.e k : ℂ)*z))
    (ha : ∀ k : d.H, ∀ y ∈ e.source, k.val • y ∈ e.source ∧
        e (k.val • y) = jet d.A d.p k.val (e y)) :
    ∃ r : ℝ, ∃ Φ : PartialDiffeomorph sideModel 𝓘(ℝ,V) (K2 × sideDisk) X ∞,
      P4.IsTube (S1 B) (disk (slice F) e) rot1 0 r Φ ∧
      MapsTo (slice F) (Metric.ball 0 r) e.target := by
  obtain ⟨R,hR,hm⟩ := near (slice F) he
  have hstab (g : T) (hg : g • disk (slice F) e 0 = disk (slice F) e 0) :
      (S1 B g).1 = 1 := by
    rw [disk_zero _ he] at hg
    exact (side_fst B g).mpr hg
  obtain ⟨r,hr,Φ,hΦ⟩ := P4.tube (I:=tmodel) (S1 B) _ hR rot1 rot_dist
    (fun t v hv => side_rotate B F rot ha t v (hm hv)) hstab ht
    (sideLocal he hc hs B F W hF)
  exact ⟨r,Φ,hΦ,fun _ h => hm (Metric.ball_subset_ball hr h)⟩

end Geo.Extend
#print axioms Geo.Extend.freeLocal
#print axioms Geo.Extend.sideLocal
#print axioms Geo.Extend.freeTube
#print axioms Geo.Extend.sideTube
