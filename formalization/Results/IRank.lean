import Results.IPrincipal
import Results.IFlow
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)



open Dynamics Comparison GeneralRank Flow Truncation
open scoped IntermediateField

/-- A torus model with its actual real coordinate dimension. -/
def TorusModel (n : ℕ) {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  Nonempty (UnitAddTorus (Fin n) ≃ₜ ↥A) ∧
  Nonempty (ChartedSpace (Fin n → ℝ) ↥A) ∧ Module.finrank ℝ (Fin n → ℝ) = n

theorem model_of_equiv (n : ℕ) {X : Type} [TopologicalSpace X] (A : Set X)
    (h : Nonempty (UnitAddTorus (Fin n) ≃ₜ ↥A)) : TorusModel n A := by
  let := torusCharts n
  exact ⟨h,⟨h.some.chartedSpace⟩,by simp⟩

/-- The transformations and the generic orbits have the same split frequency torus.
At a labelled boundary divisor a whole circle fixes the point. -/
def ActualRank (n : ℕ) : Prop :=
  let b := direction z
  let O := orbit c.choose c.choose_spec.2.1 z
  ContactTorus c cov hp ∧ rankQ b = n ∧
  Function.LeftInverse (GeneralRank.proj b) (GeneralRank.embed b) ∧
  closure (range (flow b)) = range (GeneralRank.embed b) ∧
  TorusModel n (closure (range O)) ∧
  IsOpen (principal c) ∧ Dense (principal c) ∧
  (∀ l ∈ principal c, Function.Injective (evaluate c l) ∧
    TorusModel n (closure (range fun s => O s l))) ∧
  ∀ (l : level c.choose) (i : ι), i ∈ face l.val →
    Function.Injective (rayCircle (v:=v) i) ∧ ∀ t, evaluate c l (rayCircle (v:=v) i t) = l

theorem actual_rank {σ : Reduction.Splitting v} (h : EquivariantBridge σ)
    (hv : ∀ k, (v k).2.2 = 1) (hc : ContactTorus c cov hp)
    {n : ℕ} (hn : rankQ (direction z) = n) : ActualRank c cov hp n := by
  subst n
  refine ⟨hc,rfl,GeneralRank.split _,GeneralRank.closure_range _,
    model_of_equiv _ _ (orbit_rank c cov hp hc),principal_open c cov hv,
    principal_dense c cov,?_,ray_fixes c hv⟩
  intro l hl
  have hi := principal_free c cov h l hl
  exact ⟨hi,model_of_equiv _ _ (orbit_point_rank c l hi)⟩

def CertifiedPentagon (w : Plane) : Prop :=
  w 0 ∈ PentagonExact.isolator ∧ PentagonExact.elim (w 0) = 0 ∧
  w 1 = PentagonExact.numA (w 0) / PentagonExact.numB (w 0) ∧
  ∀ a b d : ℚ, (a : ℝ) + b*w 0 + d*w 1 = 0 → a = 0 ∧ b = 0 ∧ d = 0

theorem pentagon_identified (w : Plane) (hw : PolarMinimum PentagonGeometry.fan w) :
    CertifiedPentagon w ∧ rankQ (direction w) = 3 := by
  obtain ⟨x,hx,hi,he,hy,_,hm,indep,_⟩ := PentagonGeometry.attained
  have eq := (hw.2 x hx).2.mp (le_antisymm (hw.2 x hx).1 (hm w hw.1).1)
  subst x
  exact ⟨⟨hi,he,hy,indep⟩,GeneralRank.pentagon_rank _ _ indep⟩

def CertifiedHexagon (t : ℝ) : Prop :=
  t ∈ Ioo (0:ℝ) 1 ∧ HexagonExact.poly t = 0 ∧
  (∀ u ∈ Ioo (0:ℝ) 1, HexagonExact.poly u = 0 → u = t) ∧
  (∀ q : ℚ, t ≠ q) ∧
  (∀ a b : ℚ, (a : ℝ) * 3 + b*(9*t) = 0 → a = 0 ∧ b = 0) ∧
  direction ![1,3*t] 0 = direction ![1,3*t] 2

theorem hexagon_identified (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (he : HexagonExact.poly t = 0)
    (hb : direction ![1,3*t] = ![3,9*t,3]) :
    CertifiedHexagon t ∧ rankQ (direction ![1,3*t]) = 2 := by
  have hi := HexagonToric.irrationalRoot t he
  refine ⟨⟨ht,he,fun u hu e => HexagonExact.realRoot.unique ⟨hu,e⟩ ⟨ht,he⟩,
    hi,?_,by rw [hb]; rfl⟩,by rw [hb]; exact GeneralRank.hexagon_rank _ hi⟩
  intro a b hab
  by_cases h : b = 0
  · subst b
    simpa using hab
  exfalso
  apply hi (-a/(3*b))
  push_cast
  rw [eq_div_iff (mul_ne_zero (by norm_num) (show (b:ℝ) ≠ 0 by exact_mod_cast h))]
  linarith

variable (F : Fan ι)

def DegreeDiscrepancy (n d predicted : ℕ) : Prop :=
  (∃! ν, ExactVolume c cov hp F d ν) ∧
  2^(n-1) = predicted ∧
  ∀ ν, ExactVolume c cov hp F d ν →
    MetricRatio c ν = 2 * F.polarArea z / 27 ∧
    Module.finrank ℚ ℚ⟮MetricRatio c ν⟯ = d ∧
    Module.finrank ℚ ℚ⟮MetricRatio c ν⟯ ≠ 2^(n-1)

theorem discrepancy {n d predicted : ℕ} (hd : ∃! ν, ExactVolume c cov hp F d ν)
    (eq : 2^(n-1) = predicted) (ne : d ≠ predicted) :
    DegreeDiscrepancy c cov hp F n d predicted := by
  refine ⟨hd,eq,?_⟩
  intro ν hν
  obtain ⟨_,_,_,_,_,_,_,_,_,hr,_,_,_,deg⟩ := hν
  exact ⟨hr,deg,by rw [deg,eq]; exact ne⟩

end PolarVolumes.Analytic.LinkIntegral
