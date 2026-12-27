import Results.ChartPair
import Results.BoundaryData
import Results.LiftElliptic

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Matrix MeasureTheory Filter
open scoped ContDiff MatrixOrder Topology
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (v : ι → Vec) (F : Fan ι) (z : Plane)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body) (hg : GoodCone.good v F.next)

lemma compact_lift_of_bounds {U : Set (Fin 2 → ℂ)} (b : Plane) (r : ℝ)
    (he : closure U ⊆ y ⁻¹' Metric.closedBall b r) : IsCompact (closure U) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall b r).isBounded.exists_norm_le
  refine (isCompact_closedBall (0 : Fin 2 → ℂ) (4*C+1)).of_isClosed_subset isClosed_closure ?_
  intro w hw
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonempty]
  intro i
  have a : |y w i| ≤ C := (norm_le_pi_norm (y w) i).trans (hC _ (he hw))
  have h : ‖w i‖^2 / 4 ≤ C := (le_abs_self (y w i)).trans a
  nlinarith only [h,sq_nonneg (‖w i‖-1/2)]

set_option maxHeartbeats 420000 in
theorem small_lift (T : Plane ≃ₗ[ℝ] Plane) (q₀ q : Plane) (D : Set Plane)
    (ho : IsOpen D) (hq : corner T q₀ q ∈ D) :
    ∃ s : Set Plane, IsOpen s ∧ q ∈ s ∧
      MapsTo (corner T q₀) s D ∧
      IsCompact (closure (liftPoint T q₀ ⁻¹' s)) ∧
      MapsTo y (closure (liftPoint T q₀ ⁻¹' s)) D := by
  let b := corner T q₀ q
  obtain ⟨r,hr,hd⟩ := Metric.isOpen_iff.mp ho _ hq
  let s := corner T q₀ ⁻¹' Metric.ball b (r/2)
  have hc : Continuous (corner T q₀) :=
    T.continuous_of_finiteDimensional.comp ((show Continuous (id : Plane → Plane) from continuous_id).sub (continuous_const (y:=q₀)))
  have he : closure (liftPoint T q₀ ⁻¹' s) ⊆ y ⁻¹' Metric.closedBall b (r/2) := by
    refine closure_minimal ?_ (Metric.isClosed_closedBall.preimage y_smooth.continuous)
    intro w hw
    change corner T q₀ (liftPoint T q₀ w) ∈ Metric.ball b (r/2) at hw
    rw [corner_lift] at hw
    exact Metric.ball_subset_closedBall hw
  have ht : Metric.closedBall b (r/2) ⊆ D :=
    (Metric.closedBall_subset_ball (show r/2 < r by linarith)).trans hd
  refine ⟨s,Metric.isOpen_ball.preimage hc,(show corner T q₀ q ∈ Metric.ball b (r/2) from Metric.mem_ball_self (half_pos hr)),
    fun _ h => ht (Metric.ball_subset_closedBall h),?_,fun _ h => ht (he h)⟩
  exact compact_lift_of_bounds b (r/2) he

def Covered (v : ι → Vec) (z : Plane) (s : Set Plane) : Prop :=
  ∃ (i j : ι) (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (D : Set Plane),
    Patch v z T q₀ i j D ∧ MapsTo (corner T q₀) s D ∧
    IsCompact (closure (liftPoint T q₀ ⁻¹' s)) ∧
    MapsTo y (closure (liftPoint T q₀ ⁻¹' s)) D ∧ s ∩ sector T q₀ ⊆ body v z

include hv hz hg in
theorem chart_cover (q : Plane) (hq : q ∈ body v z) :
    ∃ s : Set Plane, IsOpen s ∧ q ∈ s ∧ Covered v z s := by
  obtain ⟨i,j,T,q₀,hij,hm,hp⟩ := chart_pair v F z hv hz hg q hq
  let D := ⋂ l ∈ rest i j, {t | 0 < Residual.labels v z (fromCorner T q₀ t) l}
  have ho : IsOpen D := by
    refine isOpen_biInter_finset fun l _ => isOpen_lt continuous_const ?_
    exact (continuous_apply l).comp ((Residual.labels_continuous v z).comp fromCorner_smooth.continuous)
  have hp' : corner T q₀ q ∈ D := by
    refine mem_iInter₂.mpr fun l hl => ?_
    change 0 < Residual.labels v z (fromCorner T q₀ (corner T q₀ q)) l
    simpa [fromCorner,corner] using hp l hl
  have P : Patch v z T q₀ i j D :=
    ⟨hij,hm,ho,fun _ ht l hl => mem_iInter₂.mp ht.1 l hl⟩
  obtain ⟨s,hs,hq',hm',hk,hy⟩ := small_lift T q₀ q D ho hp'
  refine ⟨s,hs,hq',i,j,T,q₀,D,P,hm',hk,hy,?_⟩
  intro x hx
  simpa [corner,fromCorner] using P.mem (t:=corner T q₀ x) ⟨hm' hx.1,hx.2⟩

#print axioms small_lift
#print axioms chart_cover
omit [Nonempty ι] in
theorem Patch.sector_eq {T : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane} {i j : ι} {D : Set Plane}
    (P : Patch v z T q₀ i j D) (s : Set Plane) (hs : MapsTo (corner T q₀) s D) :
    s ∩ sector T q₀ = s ∩ body v z := by
  ext q
  constructor
  · rintro ⟨h,hq⟩
    exact ⟨h, by simpa [fromCorner,corner] using P.mem (t:=corner T q₀ q) ⟨hs h,hq⟩⟩
  · rintro ⟨h,hq⟩
    refine ⟨h,?_⟩
    intro a
    fin_cases a
    · change 0 ≤ corner T q₀ q 0
      rw [← (P.matchLabels q).1]
      exact hq _
    · change 0 ≤ corner T q₀ q 1
      rw [← (P.matchLabels q).2]
      exact hq _

def FiniteAtlas (v : ι → Vec) (z : Plane) : Prop :=
  ∃ (U : body v z → Set Plane) (t : Finset (body v z)), body v z ⊆ ⋃ i ∈ t, U i ∧
    ∀ i ∈ t, IsOpen (U i) ∧ Covered v z (U i)

include hv hz hg in
theorem finite_atlas : FiniteAtlas v z := by
  have h (x : body v z) := chart_cover v F z hv hz hg x x.property
  choose U hu using h
  have hcov : body v z ⊆ ⋃ i, U i := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,(hu ⟨x,hx⟩).2.1⟩
  obtain ⟨t,ht⟩ := (Transverse.compact F v hv z hz).elim_finite_subcover U
    (fun i => (hu i).1) hcov
  exact ⟨U,t,ht,fun i _ => ⟨(hu i).1,(hu i).2.2⟩⟩

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
theorem pentagon_atlas (h : z ∈ interior PentagonGeometry.fan.body) :
    FiniteAtlas PentagonToric.ray z := by
  refine finite_atlas _ _ _ GoodCone.Pentagon.dual_eq h ?_
  rw [show PentagonGeometry.fan.next = PentagonToric.nextIndex by funext i; fin_cases i <;> rfl]
  exact GoodCone.Pentagon.all_faces

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
theorem hexagon_atlas (h : z ∈ interior HexagonFan.fan.body) :
    FiniteAtlas HexagonToric.ray z := by
  refine finite_atlas _ _ _ GoodCone.Hexagon.dual_eq h ?_
  rw [show HexagonFan.fan.next = HexagonToric.nextIndex by funext i; fin_cases i <;> rfl]
  exact GoodCone.Hexagon.all_faces

#print axioms Patch.sector_eq
#print axioms finite_atlas
#print axioms pentagon_atlas
#print axioms hexagon_atlas
end PolarVolumes.LocalLift

