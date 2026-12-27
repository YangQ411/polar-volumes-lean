import Strengthening.ToricChart
import Strengthening.CellsGeometry
import Strengthening.GlobalFields

/-! Genuine toric realizations of the determinant cubic. -/
noncomputable section
namespace Strengthening
open P3A P2B Extremal RoundFour PolarVolumes PolarVolumes.Area Wach
open _root_.Toric
open scoped Matrix IntermediateField Real
set_option maxHeartbeats 15000000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 3500

variable {k n : ℕ} {b : E 3} {v : ℝ} {C : Set P6.Dual}
  {W : Finset (Z 3)} {L : P6.Dual} {a : SliceFrame L}

private theorem optimizer_fields : OptimizerFields := by
  intro m inst q s x G hg hs hx hm hu
  exact global_fields q s x hg hs hx hm hu

/-- All admissible cyclic orderings of the actual slice vertices. -/
def Enumerates [NeZero n] (P : Set Plane) (q : Fin n → Pt ℚ) : Prop :=
  (edgeFrame (realVertices q)).Genuine ∧
    Set.range (fun i => ![(realVertices q i).1,(realVertices q i).2] : Fin n → Plane) =
      P.extremePoints ℝ

theorem any_slice_chart [NeZero n] (d : SliceData k b v C W L a)
    (q : Fin n → Pt ℚ) (h : Enumerates (a.body W) q) : PolygonChart (a.body W) q := by
  have e := h.2.trans d.vertices
  obtain ⟨hi,ha⟩ := frame_dictionary _ h.1 (a.body W) (by rw [e]; rfl)
  exact ⟨rat_genuine q h.1,h.1,h.2,hi,fun x _ => ha x⟩

theorem slice_optimum [NeZero n] (d : SliceData k b v C W L a)
    (q : Fin n → Pt ℚ) (h : Enumerates (a.body W) q) :
    Set.range (rayRow a.A ∘ realVertices q) = ivec '' (W : Set (Z 3)) ∧
    ToricOptimum (a.body W) q ((3:ℝ)⁻¹ • a.pt b) b v a.A := by
  let z := (3:ℝ)⁻¹ • a.pt b
  have c := any_slice_chart d q h
  have uniq := (polygon_point_bound a.sites_finite a.sites_rat
    ⟨z,d.interior_pt⟩ d.lower d.count).1
  obtain ⟨hb,_,hv,_,_,hj,he,_⟩ := frame_identity d
  exact ⟨slice_rows d c,optimizer_chart optimizer_fields c ⟨d.interior_pt,d.minimum⟩
    uniq a.reg hb hv hj he⟩

def AllFrames (k : ℕ) (b : E 3) (v : ℝ) (C : Set P6.Dual) : Prop :=
  ∃ (W : Finset (Z 3)) (L : P6.Dual), Nonempty (SliceFrame L) ∧
    ∀ a : SliceFrame L, SliceData k b v C W L a ∧
      ∃ (_ : NeZero W.card) (q : Fin W.card → Pt ℚ),
        Set.range (rayRow a.A ∘ realVertices q) = ivec '' (W : Set (Z 3)) ∧
        ToricOptimum (a.body W) q ((3:ℝ)⁻¹ • a.pt b) b v a.A

theorem all_frames (hc : Competitor k b v C) : AllFrames k b v C := by
  obtain ⟨W,L,ne,h⟩ := (I2_frame hc).1
  refine ⟨W,L,ne,fun a => ?_⟩
  have d := (h a).1
  have hn := d.lower
  let inst : NeZero W.card := ⟨by omega⟩
  obtain ⟨q,_,hp,he,_⟩ := polygon_frame a.sites_finite a.sites_rat d.lower d.count
  exact ⟨d,inst,q,slice_optimum d q ⟨hp,he⟩⟩

def integralVertices (p : Fin n → Sharp.V ℤ) : Fin n → Pt ℚ :=
  fun i => ((p i).1,(p i).2)

theorem integral_chart [NeZero n] (p : Fin n → Sharp.V ℤ)
    (hn : 3 ≤ n) (hp : Sharp.Admissible p) : PolygonChart (Sharp.hull p) (integralVertices p) := by
  let q := integralVertices p
  have e : (fun i => ![(realVertices q i).1,(realVertices q i).2] : Fin n → Plane) =
      Sharp.castV ∘ p := by
    funext i
    simp [realVertices,q,integralVertices,Sharp.castV]
  obtain ⟨hq,hr⟩ := rational_genuine q hn (by rw [e]; exact hp.edge)
  obtain ⟨hi,ha⟩ := frame_dictionary _ hr (Sharp.hull p) (by rw [e]; rfl)
  exact ⟨hq,hr,(congrArg Set.range e).trans hp.extreme,hi,fun x _ => ha x⟩

theorem integral_slice [NeZero n] (d : SliceData k b v C W L a)
    (p : Fin n → Sharp.V ℤ) (hn : 3 ≤ n) (hp : Sharp.Admissible p)
    (hA : a.A = 1) (he : a.body W = Sharp.hull p) :
    ToricOptimum (Sharp.hull p) (integralVertices p) ((3:ℝ)⁻¹ • a.pt b) b v 1 := by
  have c := integral_chart p hn hp
  have h : Enumerates (a.body W) (integralVertices p) := by
    rw [he]
    exact ⟨c.genuine,c.vertices⟩
  have ho := (slice_optimum d _ h).2
  rwa [he,hA] at ho

section
open PolarVolumes.Analytic LinkIntegral MeasureTheory Set TopologicalSpace Transverse
open ConeHessian Dynamics Moment Comparison Analytic.Patch
open Sharp RoundTwo.Gen Fwd Fwd.Realization
open scoped ENNReal ContDiff Manifold Topology Classical

/-- These are actual realizations with the measured direction and scalar
of the original anchored integral diagram, including the triangle. -/
theorem integral_realization {r : Sharp.Param k ℤ} {z : Plane}
    (hs : Strict (Sharp.point r)) (hw : Sharp.Witness (k+3) (Sharp.hull (Sharp.point r)) z) :
    ∃ v C, Competitor k (direction z) v C ∧
      ToricOptimum (Sharp.hull (Sharp.point r)) (integralVertices (Sharp.point r))
        z (direction z) v 1 := by
  let _ := linkChart hs
  let _ := coneChart hs
  obtain ⟨S,c,hp,se,_,_,_,hsc,hb,ν,hν,he,hv,hfield,_⟩ := fullLevel hs hw
  let _ := Section.levelSpace (Section.potential_data (covered hs) c) hp (covered hs)
  have hl := Fwd.Realization.identify c (covered hs) hp (equivariant hs) se ν hν he.1.2.2.1
  have hg := Geo.Forward.ofForward hl hsc hb
  obtain ⟨_,hc⟩ := of_eligible hg
  have ch := integral_chart _ (by omega : 3 ≤ k+3) (Sharp.model hs).1
  refine ⟨_,_,hc,optimizer_chart optimizer_fields ch hw.2.2.1 hw.2.1
    (by simp) ?_ ?_ (direction_field z) hfield⟩
  · rw [Matrix.vecMul_one]; rfl
  · simp only [Matrix.det_one,abs_one,mul_one]
    exact hv

end

/-- Every competitor has all its rational-height formulas. Any enumerated
slice can be used directly. The integral case is attained for each k.
No realization assumption is imposed on the upper-domain competitors. -/
theorem II2_toric (k : ℕ) :
    (∀ b v C, Competitor k b v C → AllFrames k b v C) ∧
    (∀ b v C, Competitor k b v C →
      ∀ (W : Finset (Z 3)) (L : P6.Dual) (a : SliceFrame L), SliceData k b v C W L a →
      ∀ (n : ℕ) [NeZero n] (q : Fin n → Pt ℚ), Enumerates (a.body W) q →
        Set.range (rayRow a.A ∘ realVertices q) = ivec '' (W : Set (Z 3)) ∧
        ToricOptimum (a.body W) q ((3:ℝ)⁻¹ • a.pt b) b v a.A) ∧
    (∀ b v C, Competitor k b v C →
      ∀ (W : Finset (Z 3)) (L : P6.Dual) (a : SliceFrame L), SliceData k b v C W L a →
      ∀ (n : ℕ) [NeZero n] (p : Fin n → Sharp.V ℤ), 3 ≤ n → Sharp.Admissible p →
        a.A = 1 → a.body W = Sharp.hull p →
        ToricOptimum (Sharp.hull p) (integralVertices p) ((3:ℝ)⁻¹ • a.pt b) b v 1) ∧
    ∃ (r : Sharp.Param k ℤ) (z : Plane) (v : ℝ) (C : Set P6.Dual),
      Sharp.Admissible (Sharp.point r) ∧
      Competitor k (Comparison.direction z) v C ∧
      ToricOptimum (Sharp.hull (Sharp.point r)) (integralVertices (Sharp.point r))
        z (Comparison.direction z) v 1 := by
  obtain ⟨r,z,hs,hw⟩ := Fwd.select k
  obtain ⟨v,C,hc,ho⟩ := integral_realization hs hw
  exact ⟨fun _ _ _ => all_frames,fun _ _ _ _ _ _ _ d _ _ => slice_optimum d,
    fun _ _ _ _ _ _ _ d _ _ => integral_slice d,
    r,z,v,C,(Sharp.model hs).1,hc,ho⟩

end Strengthening
