import Geo.ExtendInverse
import Straight

noncomputable section
open P3 P3A P2B Set Filter Topology Module
open scoped Manifold ContDiff
namespace Geo.Extend
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5000

variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
  {d : Base X V} {b : E 3} {M : X → P6.Dual} {r : X → ℝ}

theorem side_center (q : RawSide d) (f : sideDisk → ℝ) :
    sideChange q M f 0 = (sideRead q M 0,0) := by simp [sideChange]

theorem side_dist (w : E 2) (h : Circle) (z : sideDisk) :
    dist (rot1 h z) (w,0) = dist z (w,0) := by
  simp [rot1,Prod.dist_eq]

variable [IsManifold 𝓘(ℝ,V) ∞ X] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
  (c : AtUnit d b M r)

include c in
theorem freeNormal (q : RawFree d) :
    ∃ (σ : E 3 → X) (R : ℝ)
      (Φ : PartialDiffeomorph freeModel 𝓘(ℝ,V) (P6.Tor × E 3) X ∞),
      σ (freeRead q M 0) = d.p ∧
      P4.IsTube S0 σ rot0 (freeRead q M 0) R Φ ∧
      ∀ x ∈ Φ.source, (fun i : Fin 3 => M (Φ x) (Pi.single i 1)) = x.2 := by
  have heq (h : Unit) (z : E 3) (_ : z ∈ Metric.ball 0 q.R) :
      disk (slice q.F) q.e (rot0 h z) = S0.symm (1,h) • disk (slice q.F) q.e z := by
    change _ = S0.symm 1 • _
    rw [map_one,one_smul]; rfl
  have hstab (g : T) (hg : g • disk (slice q.F) q.e 0 = disk (slice q.F) q.e 0) :
      (S0 g).1 = 1 := by
    rw [disk_zero _ q.good] at hg
    change g ∈ d.H at hg
    rw [q.free,Subgroup.mem_bot] at hg
    rw [hg,map_one]; rfl
  obtain ⟨σ,R,Φ,hσ,hΦ,hn⟩ := normalizedTube (I:=torModel) S0 (disk (slice q.F) q.e)
    rot0 (freeRead q M) (freeIFT q (c.tensors _ q.good)) (fun _ _ => rfl)
    (fun _ _ => rfl) q.tube.pos (fun _ _ _ => rfl) heq hstab c.translate
    (freeLocal q.good c.chart c.two q.F q.formula)
  refine ⟨σ,R,Φ,hσ.trans (disk_zero _ q.good),hΦ,?_⟩
  intro x hx
  obtain ⟨z,_,hz,he⟩ := hn x hx
  rw [he,c.invariance]
  exact hz

include c in
theorem sideNormal (q : RawSide d) {R : ℝ} (hp : 0 < R) (hle : R ≤ q.R)
    (f : sideDisk → ℝ) (hc : ContDiffOn ℝ ∞ f (Metric.ball 0 R))
    (pos : ∀ v ∈ Metric.ball 0 R, 0 < f v)
    (fac : ∀ v ∈ Metric.ball 0 R,
      M (disk (slice q.F) q.e v) (ivec (q.B.U (1,0))) = (‖v.2‖^2/2)*f v) :
    ∃ (σ : sideDisk → X) (ρ : ℝ)
      (Φ : PartialDiffeomorph sideModel 𝓘(ℝ,V) (K2 × sideDisk) X ∞),
      σ (sideChange q M f 0) = d.p ∧
      P4.IsTube (S1 q.B) σ rot1 (sideChange q M f 0) ρ Φ ∧
      ∀ x ∈ Φ.source, (fun i : Fin 2 => M (Φ x) (q.B.A (0,Pi.single i 1))) = x.2.1 ∧
        M (Φ x) (ivec (q.B.U (1,0))) = ‖x.2.2‖^2/2 := by
  let σ := disk (slice q.F) q.e
  have heq (h : Circle) (z : sideDisk) (hz : z ∈ Metric.ball 0 R) :
      σ (rot1 h z) = (S1 q.B).symm (1,h) • σ z :=
    side_rotate q.B q.F q.rotation q.linear h z (q.near (Metric.ball_subset_ball hle hz))
  have hstab (g : T) (hg : g • σ 0 = σ 0) : (S1 q.B g).1 = 1 := by
    rw [show σ 0 = d.p from disk_zero _ q.good] at hg
    exact (side_fst q.B g).mpr hg
  have hd (h z) : dist (rot1 h z) (sideChange q M f 0) = dist z (sideChange q M f 0) := by
    rw [side_center,side_dist]
  have eq (h z) (hz : z ∈ Metric.ball 0 R) :
      sideChange q M f (rot1 h z) = rot1 h (sideChange q M f z) := by
    have hm : rot1 h z ∈ Metric.ball 0 R := by rwa [Metric.mem_ball,rot_dist,← Metric.mem_ball]
    have hi : M (σ (rot1 h z)) = M (σ z) := by rw [heq h z hz,c.invariance]
    apply Prod.ext
    · change (fun i => M (σ (rot1 h z)) (q.B.A (0,Pi.single i 1))) =
        (fun i => M (σ z) (q.B.A (0,Pi.single i 1)))
      rw [hi]
    · exact P5.scale_rotate z.2 h (x:=f (rot1 h z)) (y:=f z)
        ((fac _ hm).symm.trans ((congrArg (fun l : P6.Dual => l (ivec (q.B.U (1,0)))) hi).trans
          (fac _ hz)))
  have h0 := Metric.mem_ball_self (x:=(0:sideDisk)) hp
  have hlocal := sideIFT q (c.tensors _ q.good) hc Metric.isOpen_ball h0 (pos _ h0)
  obtain ⟨τ,ρ,Φ,hτ,hΦ,hn⟩ := normalizedTube (I:=tmodel) (S1 q.B) σ rot1 (sideChange q M f)
    hlocal rot_dist hd hp eq heq hstab c.translate (sideLocal q.good c.chart c.two q.B q.F q.W q.formula)
  refine ⟨τ,ρ,Φ,hτ.trans (disk_zero _ q.good),hΦ,?_⟩
  intro x hx
  obtain ⟨z,hz,hh,he⟩ := hn x hx
  rw [he,c.invariance,← hh]
  refine ⟨rfl,?_⟩
  exact (fac z hz).trans (P5.scale_energy z.2 (pos z hz).le).symm

end Geo.Extend
#print axioms Geo.Extend.freeNormal
#print axioms Geo.Extend.sideNormal
