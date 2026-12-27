import Strengthening.SmallStabilizer
import Strengthening.SmallTriangle
import Strengthening.Rank
import Toric.Many

noncomputable section
namespace Strengthening
open PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Area Transverse
open ConeHessian Dynamics Moment Comparison Analytic.Patch
open Sharp RoundTwo.Gen Fwd Fwd.Realization RoundFour
open P2B P3A PolarVolumes.GeneralRank
open _root_.Toric
open scoped ENNReal ContDiff Manifold Real Topology Classical IntermediateField
set_option maxHeartbeats 15000000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 3500

def member (k h : ℕ) (b : E 3) (v : ℝ) (C : Set P6.Dual) (A : Finset (Z 3)) : Prop :=
  Competitor k b v C ∧ rankQ b = 3 ∧ ℚ⟮v⟯ = reebField b ∧
  Module.finrank ℚ (reebField b) = 2*k^2+k+1 ∧ A.card = h ∧
  Set.InjOn (weight b) (A : Set (Z 3)) ∧
  ∀ m ∈ A, latticeAtom C m ∧ ℚ⟮weight b m⟯ = reebField b

def slopeChar (t : ℕ) := toLattice (slopeVec t)

theorem slope_formula (z : Plane) (t : ℕ) :
    weight (direction z) (slopeChar t) = 3*(z 1 - t*z 0 + t) := by
  rw [slopeChar,weight_delta]
  simp [delta,direction,dotProduct,Fin.sum_univ_succ,slopeVec]
  ring

theorem I3_lattice {k h T : ℕ} (hk : 1 ≤ k) (s : Param k ℤ) (z : Plane)
    (hs : Strict (Sharp.point s)) (hw : Sharp.Witness (k+3) (hull (Sharp.point s)) z)
    (ht : 2*k^2+k+1+h ≤ T) (hT : Tall T (Sharp.point s)) :
    let v := 2 * RoundTwo.Minimum.area (hull (Sharp.point s)) z / 27
    let C := characterCone (Fwd.ray s)
    ∃ (bad S : Finset ℕ), bad.card ≤ 2*k^2+k+1-1 ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ 2*k^2+k+1+h →
        latticeAtom C (slopeChar t) ∧
        weight (direction z) (slopeChar t) = 3*(z 1 - t*z 0 + t) ∧
        (t ∉ bad → ℚ⟮weight (direction z) (slopeChar t)⟯ = reebField (direction z))) ∧
      (∀ t ∈ S, 1 ≤ t ∧ t ≤ 2*k^2+k+1+h ∧ t ∉ bad) ∧
      member k h (direction z) v C (S.image slopeChar) := by
  let _ := linkChart hs
  let _ := coneChart hs
  obtain ⟨S,c,hp,se,_,_,_,hsc,hb,ν,hν,he,hv,_,_,hd⟩ := fullLevel hs hw
  let _ := Section.levelSpace (Section.potential_data (covered hs) c) hp (covered hs)
  have hl := Fwd.Realization.identify c (covered hs) hp (equivariant hs) se ν hν he.1.2.2.1
  obtain ⟨L,d,hf⟩ := Geo.Forward.ofForward hl hsc hb
  have hc : Competitor k (direction z) ((ν univ).toReal / π^3) (insert 0 (range (L.μ d))) :=
    ⟨_,_,_,_,_,_,_,_,_,_,ν,L,d,hf,rfl,rfl⟩
  have hr := maximal_rank hk hc hd
  have ec := ray_cone L d hf s hs hr rfl (level_fixed hs c)
  have heq := hc.bound.2.2.2.2.2 hd
  have hfin := hc.bound.1
  have hj := direction_field z
  have hdim : Module.finrank ℚ (reebField (direction z)) = 2*k^2+k+1 := by
    rw [← heq]; exact hd
  rw [hv,ec] at hc
  rw [hv] at heq
  rw [hj] at hfin
  obtain ⟨bad,bc,bg⟩ := badSlopes (z 0) (z 1) (jointField z) rfl hfin
  rw [← hj,hdim] at bc
  let D := 2*k^2+k+1
  have enough : h ≤ ((Finset.Icc 1 (D+h)) \ bad).card := by
    apply le_trans _ (Finset.le_card_sdiff bad _)
    rw [Nat.card_Icc]
    unfold D
    omega
  obtain ⟨A,ha,card⟩ := Finset.exists_subset_card_eq enough
  have hat (t) (hA : t ∈ A) : 1 ≤ t ∧ t ≤ D+h ∧ t ∉ bad := by
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp (ha hA)
    exact ⟨(Finset.mem_Icc.mp a).1,(Finset.mem_Icc.mp a).2,b⟩
  have atom' (t) (hu : t ≤ D+h) :
      latticeAtom (characterCone (Fwd.ray s)) (slopeChar t) :=
    (atom_iff_lattice _ _).mpr (slopeVec_atom s hk hT t (hu.trans ht))
  have gen (t) (hn : t ∉ bad) : ℚ⟮weight (direction z) (slopeChar t)⟯ = reebField (direction z) := by
    rw [slopeChar,weight_delta,slopeVec_field,bg _ hn,hj]
  have hin : Function.Injective slopeChar := latticeEquiv.injective.comp slopeVec_injective
  refine ⟨bad,A,bc,fun t _ hu => ⟨atom' t hu,slope_formula z t,gen t⟩,hat,
    hc,hr,heq,hdim,(Finset.card_image_of_injective _ hin).trans card,
    (weight_injective hr).injOn,?_⟩
  intro m hm
  obtain ⟨t,ha',rfl⟩ := Finset.mem_image.mp hm
  exact ⟨atom' t (hat t ha').2.1,gen t (hat t ha').2.2⟩

structure Collection where
  b : E 3
  v : ℝ
  C : Set P6.Dual
  A : Finset (Z 3)

def properties (k h : ℕ) (w : Collection) : Prop := member k h w.b w.v w.C w.A

theorem I3 (k h : ℕ) (hk : 1 ≤ k) (_hh : 1 ≤ h) (ε : ℝ) (he : 0 < ε) :
    ∃ w : Collection, properties k h w ∧ 0 < w.v ∧ w.v < ε := by
  obtain ⟨T,ht,_,s,z,hs,_,_,hw,hT,hp,hu,_⟩ := I3_height k h hk ε he
  obtain ⟨_,A,_,_,_,hm⟩ := I3_lattice hk s z hs hw ht hT
  exact ⟨⟨direction z,_,characterCone (ray s),A.image slopeChar⟩,hm,hp,hu⟩

open Filter Topology in
theorem I3_sequence (k : ℕ) (hk : 1 ≤ k) :
    ∃ w : ℕ → Collection,
      (∀ j, properties k (j+1) (w j) ∧ 0 < (w j).v ∧ (w (j+1)).v < (w j).v/2) ∧
      Tendsto (fun j => (w j).v) atTop (𝓝 0) ∧
      Tendsto (fun j => (w j).A.card) atTop atTop := by
  obtain ⟨w,hw,hv,hj⟩ := choose_sequence Collection.v (properties k)
    (fun h hh => I3 k h hk hh)
  refine ⟨w,hw,hv,?_⟩
  have eq : (fun j => (w j).A.card) = fun j : ℕ => j+1 :=
    funext fun j => (hw j).1.2.2.2.2.1
  rwa [eq]

end Strengthening
