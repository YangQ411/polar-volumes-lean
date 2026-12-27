import Results.DInverseCases
import Results.CPathPolygon
import Results.DInverseMain
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)

include hz in
theorem entropy_inverse (T : Target (body v z)) (he : EntropyStart height hv z T)
    (cover : RealizedCover v z) :
    ∃ (I : Type) (_ : Finite I) (A : Cover I Z4 Plane) (_ : Genuine v z A)
        (φ₀ : Plane → ℝ) (p₀ : Plane → Plane),
      PathData (body v z) φ₀ p₀ ∧ First φ₀ p₀ p₀ 0 0 ∧ Normalized φ₀ φ₀ p₀ ∧
      ∀ α : ℝ, 0 < α → α < 1 →
      ∃ (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
        (n : A.TwoSpace α →L[ℝ] ℝ) (a : A.TwoSpace α)
        (B : (A.TwoSpace α × ℝ) ≃L[ℝ] (A.ZeroSpace α × ℝ)) (C : ℝ),
        0 < C ∧ GeometricOperator v F z (fun _ => 0) α L ∧
        (∀ u, n u = ∫ x, jetValue u (p₀ x) ∂jacMeasure p₀) ∧
        (∀ x, (A.inclusion α a).val.val.1 x = 1) ∧
        (∀ u d, B (u,d) = (L u - d • A.inclusion α a,n u)) ∧
        ∀ g b, let s := B.symm (g,b)
               ‖s.1‖ + |s.2| ≤ C * (‖g‖ + |b|) ∧
               s.2 = -(∫ q in body v z, descend g q) / volume.real (body v z) := by
  obtain ⟨I,hI,A,hU,hp,_⟩ := cover
  let H : Genuine v z A := ⟨hU,hp⟩
  obtain ⟨dh,dk,hd,b,D,eq,hn⟩ := he
  refine ⟨I,hI,A,H,_,_,D,eq,hn,?_⟩
  intro α ha hl
  obtain ⟨W,hw,m,R,L,n,a,X,B,C,hC,_,_,_,_,hL,hmean,_,h1,_,_,_,_,_,_,hB,hout⟩ :=
    geometric_augmented_equiv height hv hz D (fun _ => 0) (fun _ => 0)
      dh dk hd H ha hl b 0 hn (InverseStage.start D)
  refine ⟨L,n,a,B,C,hC,hL,hmean,h1,?_,?_⟩
  · intro u d
    simpa only [zero_smul,add_zero] using hB u d
  intro g b'
  have hh := hout g b'
  exact ⟨hh.2.2.1,hh.2.2.2 rfl⟩

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem pentagon_initial_inverse :
    ∃ z, Comparison.Statement PentagonGeometry.fan z 3 11 univ ∧
      ReebSlice.Minimizes PentagonToric.ray (Comparison.direction z) ∧
    let v := PentagonToric.ray
    let F := PentagonGeometry.fan
    ∃ (I : Type) (_ : Finite I) (A : Cover I Z4 Plane) (_ : Genuine v z A)
        (φ₀ : Plane → ℝ) (p₀ : Plane → Plane),
      PathData (body v z) φ₀ p₀ ∧ First φ₀ p₀ p₀ 0 0 ∧ Normalized φ₀ φ₀ p₀ ∧
      ∀ α : ℝ, 0 < α → α < 1 →
      ∃ (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
        (n : A.TwoSpace α →L[ℝ] ℝ) (a : A.TwoSpace α)
        (B : (A.TwoSpace α × ℝ) ≃L[ℝ] (A.ZeroSpace α × ℝ)) (C : ℝ),
        0 < C ∧ GeometricOperator v F z (fun _ => 0) α L ∧
        (∀ u, n u = ∫ x, jetValue u (p₀ x) ∂jacMeasure p₀) ∧
        (∀ x, (A.inclusion α a).val.val.1 x = 1) ∧
        (∀ u d, B (u,d) = (L u - d • A.inclusion α a,n u)) ∧
        ∀ g b, let s := B.symm (g,b)
               ‖s.1‖ + |s.2| ≤ C * (‖g‖ + |b|) ∧
               s.2 = -(∫ q in body v z, descend g q) / volume.real (body v z) := by
  obtain ⟨z,h,m,T,s⟩ := pentagon_entropy_start
  exact ⟨z,h,m,entropy_inverse PentagonToric.height_one GoodCone.Pentagon.dual_eq
    h.1 T s (pentagon_cover h.1)⟩

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem hexagon_initial_inverse :
    ∃ a ∈ Ioo (0:ℝ) 1, HexagonExact.poly a = 0 ∧
      Comparison.Statement HexagonFan.fan ![1,3*a] 2 3 Flow.diagonal ∧
      ReebSlice.Minimizes HexagonToric.ray ![3,9*a,3] ∧
    let z := (![1,3*a] : Plane)
    let v := HexagonToric.ray
    let F := HexagonFan.fan
    ∃ (I : Type) (_ : Finite I) (A : Cover I Z4 Plane) (_ : Genuine v z A)
        (φ₀ : Plane → ℝ) (p₀ : Plane → Plane),
      PathData (body v z) φ₀ p₀ ∧ First φ₀ p₀ p₀ 0 0 ∧ Normalized φ₀ φ₀ p₀ ∧
      ∀ α : ℝ, 0 < α → α < 1 →
      ∃ (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
        (n : A.TwoSpace α →L[ℝ] ℝ) (a : A.TwoSpace α)
        (B : (A.TwoSpace α × ℝ) ≃L[ℝ] (A.ZeroSpace α × ℝ)) (C : ℝ),
        0 < C ∧ GeometricOperator v F z (fun _ => 0) α L ∧
        (∀ u, n u = ∫ x, jetValue u (p₀ x) ∂jacMeasure p₀) ∧
        (∀ x, (A.inclusion α a).val.val.1 x = 1) ∧
        (∀ u d, B (u,d) = (L u - d • A.inclusion α a,n u)) ∧
        ∀ g b, let s := B.symm (g,b)
               ‖s.1‖ + |s.2| ≤ C * (‖g‖ + |b|) ∧
               s.2 = -(∫ q in body v z, descend g q) / volume.real (body v z) := by
  obtain ⟨a,ha,he,h,m,T,s⟩ := hexagon_entropy_start
  exact ⟨a,ha,he,h,m,entropy_inverse HexagonToric.height_one GoodCone.Hexagon.dual_eq
    h.1 T s (hexagon_cover h.1)⟩

#print axioms entropy_inverse
#print axioms pentagon_initial_inverse
#print axioms hexagon_initial_inverse
end PolarVolumes.LocalLift
