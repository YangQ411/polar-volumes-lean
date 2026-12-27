import Results.PlusQData
import Results.PlusOData
import Results.Cone
import Results.AnalyticChartBridge
import Results.AnalyticChartStrata
import Results.Equivariance

/-! Height-last smooth toric reductions for the two supplementary diagrams. -/
noncomputable section
namespace PolarVolumes.Plus
open Reduction Diagram
open PentagonToric (Vec det)
open scoped ContDiff Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 18000

namespace Quadratic

theorem supports : ∀ i j, if j = i ∨ j = nextIndex i then
    det (ray i) (ray (nextIndex i)) (ray j) = 0
    else 0 < det (ray i) (ray (nextIndex i)) (ray j) := by decide

theorem row_dims : Module.finrank ℝ (rowSpace ray) = 3 := by
  unfold rowSpace
  rw [finrank_span_eq_card]
  · simp
  · apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    have h₀ := congrFun hg 0
    have h₁ := congrFun hg 1
    have h₂ := congrFun hg 3
    norm_num [Fin.sum_univ_succ,rays,ray] at h₀ h₁ h₂
    fin_cases j <;> norm_num <;> linarith

theorem separates (u : ℝ × Area.Plane) (h : ∀ i, GoodCone.form (ray i) u = 0) : u = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 3
  norm_num [GoodCone.form,ray] at h0 h1 h2
  apply Prod.ext
  · change u.1 = 0
    linarith
  · apply Area.plane_ext <;> simp <;> linarith

/-- Integer right inverse in the oriented basis of rays 0, 1, 3. -/
def phaseLift (a : T) : Phase (Fin 4) :=
  ![a 1 - a 2 - 2 • a 0, a 2 + a 0 - a 1, 0, a 2 + a 0]

def splitting : Splitting ray where
  lift := phaseLift
  cont := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [phaseLift] <;> fun_prop
  proj := by
    intro t
    funext i
    fin_cases i <;> norm_num [β,phaseLift,rays,ray,Fin.sum_univ_succ] <;> abel

theorem smooth_lift : Patch.SmoothS splitting := by
  intro E inst inst' x a h k
  fin_cases k
  · exact ((h 1).sub (h 2)).sub ((h 0).nsmul 2)
  · exact ((h 2).add (h 0)).sub (h 1)
  · exact Patch.PD.const 0
  · exact (h 2).add (h 0)

theorem free_kernel (x : shell ray) (a : (β ray).ker) (ha : a +ᵥ x = x) : a = 0 :=
  kernel_free ray nextIndex completion all_faces adjacent_basis_det (by decide) x a ha

theorem latticeCone : LatticeCone fan ray nextIndex splitting := by
  refine ⟨fun i => ⟨integer_coordinates i,height_one i⟩,?_,fan.extreme,fan.inj,
    nonempty,pointed fan,section_one fan,dual_exact fan ray dual_eq,
    ⟨0,1,3,spans⟩,supports,all_faces,fun i => ⟨completion i,adjacent_basis_det i⟩,
    moment_image ray separates,has_moment ray,fun t => ⟨_,splitting.proj t⟩,
    kernel_path ray splitting,free_kernel,properties _ _ height_one,
    ReebSlice.initial_mem _ height_one separates,projection_fibres ray⟩
  intro i d _ _ h
  rw [height_one] at h
  exact isUnit_of_dvd_one h

def basisData : Analytic.BasisData ray :=
  ⟨0,1,3,full_basis_det,by decide,row_dims⟩

def patch (i : Fin 4) : Analytic.Patch ray where
  i := i
  j := nextIndex i
  c := completion i
  hd := adjacent_basis_det i
  hp k h h' := by simpa [h,h'] using supports i k
  hc := (show ∀ i, (completion i).2.2 = 0 by decide) i
  hv := height_one

def patch0 : Analytic.Patch ray := patch 0

theorem covered : Analytic.Patch.Covering ray := by
  intro x
  obtain ⟨i,hi⟩ := Analytic.Patch.cover_by nextIndex patch (fun _ => rfl) (fun _ => rfl)
    all_faces x
  exact ⟨patch i,hi⟩

theorem labels_eq :
    Set.range (Analytic.face (v:=ray)) = Analytic.Patch.labels nextIndex :=
  Analytic.Patch.all_labels _ patch (fun _ => rfl) (fun _ => rfl)
    (Analytic.Patch.cover_by _ _ (fun _ => rfl) (fun _ => rfl) all_faces)

def realPatch (i : Fin 4) : Patch ray := (patch i).realPatch basisData

theorem linkCovered : Patch.Covering splitting :=
  Patch.coverage nextIndex all_faces realPatch (fun _ => rfl) (fun _ => rfl) splitting

instance linkChart : ChartedSpace Patch.Coord (Link ray) :=
  Patch.coordSpace splitting linkCovered

instance coneChart : ChartedSpace Radial.ConeModel (Punctured ray) :=
  Radial.charts _

instance analyticChart : ChartedSpace Analytic.W (Moment.target ray) :=
  Analytic.Patch.analyticSpace covered

theorem smoothCone : SmoothCone ray := by
  let linkManifold := Patch.coordManifold splitting linkCovered smooth_lift
  exact smooth_of_atlas ray height_one free_kernel linkManifold (Radial.punctured ray)

theorem momentBridge : Moment.Bridge ray := by
  have atlas : Moment.ValidAtlas ray :=
    Moment.atlas_of_supports _ all_faces realPatch (fun _ => rfl) (fun _ => rfl) supports
  apply Moment.bridge ray atlas 0 1 3 full_basis_det
  intro y hy
  obtain ⟨F,hne,hF⟩ := Moment.target_point _ hy
    (Toric.lattice_positive _ _ _ _ full_basis_det)
  obtain ⟨i,x,hx,hrep⟩ := Toric.represent_nonvertex _ _ _ adjacent_basis_det supports
    all_faces _ _ _ full_basis_det F hne
  exact Moment.balanced_rep _ (realPatch i) (patch i).c_positive
    (basisData.off i (nextIndex i)) x hx F hrep hF

theorem equivariant : Moment.EquivariantBridge splitting :=
  Moment.equivariant splitting height_one momentBridge

theorem smooth_bridge :
    ∃ E : Diffeomorph 𝓘(ℝ,Analytic.M) 𝓘(ℝ,Analytic.W) (Punctured ray) (Moment.target ray) ∞,
      ∀ x : coneShell ray, (E (Analytic.mk x)).val = Moment.mono ray x.val := by
  obtain ⟨e,he⟩ := momentBridge
  exact Analytic.bridge_smooth e he splitting linkCovered smooth_lift covered basisData

#print axioms smooth_bridge
#print axioms labels_eq
#print axioms equivariant
#print axioms smoothCone
#print axioms latticeCone

end Quadratic

namespace Octic

theorem supports : ∀ i j, if j = i ∨ j = nextIndex i then
    det (ray i) (ray (nextIndex i)) (ray j) = 0
    else 0 < det (ray i) (ray (nextIndex i)) (ray j) := by decide

theorem row_dims : Module.finrank ℝ (rowSpace ray) = 3 := by
  unfold rowSpace
  rw [finrank_span_eq_card]
  · simp
  · apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    have h₀ := congrFun hg 0
    have h₁ := congrFun hg 1
    have h₂ := congrFun hg 4
    norm_num [Fin.sum_univ_succ,rays,ray] at h₀ h₁ h₂
    fin_cases j <;> norm_num <;> linarith

theorem separates (u : ℝ × Area.Plane) (h : ∀ i, GoodCone.form (ray i) u = 0) : u = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 4
  norm_num [GoodCone.form,ray] at h0 h1 h2
  apply Prod.ext
  · change u.1 = 0
    linarith
  · apply Area.plane_ext <;> simp <;> linarith

/-- Integer right inverse in the oriented basis of rays 0, 1, 4. -/
def phaseLift (a : T) : Phase (Fin 5) :=
  ![-a 1 - a 2, a 2 + a 0, 0, 0, a 1 + a 2 - a 0]

def splitting : Splitting ray where
  lift := phaseLift
  cont := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [phaseLift] <;> fun_prop
  proj := by
    intro t
    funext i
    fin_cases i <;> norm_num [β,phaseLift,rays,ray,Fin.sum_univ_succ] <;> abel

theorem smooth_lift : Patch.SmoothS splitting := by
  intro E inst inst' x a h k
  fin_cases k
  · exact (h 1).neg.sub (h 2)
  · exact (h 2).add (h 0)
  · exact Patch.PD.const 0
  · exact Patch.PD.const 0
  · exact ((h 1).add (h 2)).sub (h 0)

theorem free_kernel (x : shell ray) (a : (β ray).ker) (ha : a +ᵥ x = x) : a = 0 :=
  kernel_free ray nextIndex completion all_faces adjacent_basis_det (by decide) x a ha

theorem latticeCone : LatticeCone fan ray nextIndex splitting := by
  refine ⟨fun i => ⟨integer_coordinates i,height_one i⟩,?_,fan.extreme,fan.inj,
    nonempty,pointed fan,section_one fan,dual_exact fan ray dual_eq,
    ⟨0,1,4,spans⟩,supports,all_faces,fun i => ⟨completion i,adjacent_basis_det i⟩,
    moment_image ray separates,has_moment ray,fun t => ⟨_,splitting.proj t⟩,
    kernel_path ray splitting,free_kernel,properties _ _ height_one,
    ReebSlice.initial_mem _ height_one separates,projection_fibres ray⟩
  intro i d _ _ h
  rw [height_one] at h
  exact isUnit_of_dvd_one h

def basisData : Analytic.BasisData ray :=
  ⟨0,1,4,full_basis_det,by decide,row_dims⟩

def patch (i : Fin 5) : Analytic.Patch ray where
  i := i
  j := nextIndex i
  c := completion i
  hd := adjacent_basis_det i
  hp k h h' := by simpa [h,h'] using supports i k
  hc := (show ∀ i, (completion i).2.2 = 0 by decide) i
  hv := height_one

def patch0 : Analytic.Patch ray := patch 0

theorem covered : Analytic.Patch.Covering ray := by
  intro x
  obtain ⟨i,hi⟩ := Analytic.Patch.cover_by nextIndex patch (fun _ => rfl) (fun _ => rfl)
    all_faces x
  exact ⟨patch i,hi⟩

theorem labels_eq :
    Set.range (Analytic.face (v:=ray)) = Analytic.Patch.labels nextIndex :=
  Analytic.Patch.all_labels _ patch (fun _ => rfl) (fun _ => rfl)
    (Analytic.Patch.cover_by _ _ (fun _ => rfl) (fun _ => rfl) all_faces)

def realPatch (i : Fin 5) : Patch ray := (patch i).realPatch basisData

theorem linkCovered : Patch.Covering splitting :=
  Patch.coverage nextIndex all_faces realPatch (fun _ => rfl) (fun _ => rfl) splitting

instance linkChart : ChartedSpace Patch.Coord (Link ray) :=
  Patch.coordSpace splitting linkCovered

instance coneChart : ChartedSpace Radial.ConeModel (Punctured ray) :=
  Radial.charts _

instance analyticChart : ChartedSpace Analytic.W (Moment.target ray) :=
  Analytic.Patch.analyticSpace covered

theorem smoothCone : SmoothCone ray := by
  let linkManifold := Patch.coordManifold splitting linkCovered smooth_lift
  exact smooth_of_atlas ray height_one free_kernel linkManifold (Radial.punctured ray)

theorem momentBridge : Moment.Bridge ray := by
  have atlas : Moment.ValidAtlas ray :=
    Moment.atlas_of_supports _ all_faces realPatch (fun _ => rfl) (fun _ => rfl) supports
  apply Moment.bridge ray atlas 0 1 4 full_basis_det
  intro y hy
  obtain ⟨F,hne,hF⟩ := Moment.target_point _ hy
    (Toric.lattice_positive _ _ _ _ full_basis_det)
  obtain ⟨i,x,hx,hrep⟩ := Toric.represent_nonvertex _ _ _ adjacent_basis_det supports
    all_faces _ _ _ full_basis_det F hne
  exact Moment.balanced_rep _ (realPatch i) (patch i).c_positive
    (basisData.off i (nextIndex i)) x hx F hrep hF

theorem equivariant : Moment.EquivariantBridge splitting :=
  Moment.equivariant splitting height_one momentBridge

theorem smooth_bridge :
    ∃ E : Diffeomorph 𝓘(ℝ,Analytic.M) 𝓘(ℝ,Analytic.W) (Punctured ray) (Moment.target ray) ∞,
      ∀ x : coneShell ray, (E (Analytic.mk x)).val = Moment.mono ray x.val := by
  obtain ⟨e,he⟩ := momentBridge
  exact Analytic.bridge_smooth e he splitting linkCovered smooth_lift covered basisData

#print axioms smooth_bridge
#print axioms labels_eq
#print axioms equivariant
#print axioms smoothCone
#print axioms latticeCone

end Octic

end PolarVolumes.Plus
