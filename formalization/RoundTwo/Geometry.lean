import RoundTwo.Examples
import RoundTwo.Pairs
import RoundTwo.CyclicDegree
import Results.SpecialDetection

noncomputable section
open PolarVolumes.Area PolarVolumes.Incidence RoundTwo.Polygon Set
namespace RoundTwo.Geometry

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem area (G : Fan ι) (o : Plane) (ho : o ∈ interior G.body) (z : Plane)
    (hz : z ∈ interior G.body) :
    (∀ i, 0 < gap (facets G o) i (xy (z-o))) ∧
    Minimum.area G.body z = Clearing.signed (cyclic G) (facets G o) (xy (z-o)) ∧
    0 < Minimum.area G.body z ∧ DifferentiableAt ℝ (Minimum.area G.body) z := by
  obtain ⟨hp,he,_⟩ := (incidenceModel G o ho).2.1 z hz
  refine ⟨hp,?_,Minimum.positive G z hz,Minimum.smooth G z hz⟩
  change G.polarArea z = _
  rw [he]
  simp [Clearing.signed,Cyclic.half,div_eq_mul_inv,mul_comm]

def RationalRows (a : ι → ℝ × ℝ) :=
  ∃ b : ι → ℚ × ℚ, ∀ i, ((b i).1 : ℝ) = (a i).1 ∧ ((b i).2 : ℝ) = (a i).2

theorem normalize (G : Fan ι) (hr : ∀ i, RationalPoint (G.p i))
    (o : Plane) (ho : o ∈ interior G.body) (hq : RationalPoint o) :
    RationalRows (facets G o) ∧
    (∀ z, z ∈ G.body ↔ ∀ i, paired (facets G o i) (xy (z-o)) ≤ 1) ∧
    (∀ z, z ∈ interior G.body ↔ ∀ i, 0 < gap (facets G o) i (xy (z-o))) ∧
    ∀ b ∈ interior G.body, chart (facets G o) (xy (b-o)) = facets G b := by
  refine ⟨?_,fun z => inside G o z ho,fun z => Minimum.strict_chart G o z ho,
    fun b hb => normalizedChart G o b ho hb⟩
  choose q h using (fun i => Minimum.rational_normal G hr hq i)
  exact ⟨fun i => (q i 0,q i 1),fun i => ⟨h i 0,h i 1⟩⟩

/-- Realization, rational normalization and the genuine branch from unordered data. -/
theorem polygon {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hd : (interior (convexHull ℝ s)).Nonempty) {n : ℕ} (hn : 3 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ)) :
    ∃ G : Fan (Fin n), G.body = convexHull ℝ s ∧ G.next = finRotate n ∧
      range G.p = (convexHull ℝ s).extremePoints ℝ ∧
      (∀ i, Edge G.p i (finRotate n i)) ∧ (∀ i, RationalPoint (G.p i)) ∧
      ∃ o ∈ interior G.body, RationalPoint o ∧ RationalRows (facets G o) ∧
        (∃! z, z ∈ interior G.body ∧ IsMinOn G.polarArea (interior G.body) z ∧
          0 < G.polarArea z ∧ IsAlgebraic ℚ (G.polarArea z) ∧
          ∀ i, Clearing.localized (finRotate n) (facets G o) i (xy (z-o))) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨v,hi,h,hr,hb,he⟩ := realize hs hq hn count
  let G := fan hi (finRotate n) h (by simpa)
  change G.body = _ at hb
  rw [← hb] at hd
  obtain ⟨o,ho,hq'⟩ := Minimum.rational_interior hd
  refine ⟨G,hb,rfl,he,h,hr,o,ho,hq',(normalize G hr o ho hq').1,?_⟩
  have hv : PolarVolumes.Special.rationalVertices G := by
    intro i j
    obtain ⟨q,hq''⟩ := hr i j
    exact ⟨q,hq''.symm⟩
  obtain ⟨z,⟨hz,hm,_,ha⟩,hu⟩ := PolarVolumes.Special.rational_polygon G hv hd
  have ec : cyclic G = finRotate n := Equiv.ext (fun _ => rfl)
  have hc := (normalizedStationarity G o z ho hz).mp hm
  rw [ec] at hc
  obtain ⟨w,hw,hu'⟩ := G.uniqueMinimum hd
  exact ⟨z,⟨hz,hm,Minimum.positive G z hz,ha,fun i =>
    (Clearing.localized_iff (finRotate n) _ i _ (fun j => (h j).1)).mpr hc⟩,
      fun y hy => (hu' y ⟨hy.1,hy.2.1⟩).trans (hu' z ⟨hz,hm⟩).symm⟩

variable {v : ι → Plane} {σ : Equiv.Perm ι}
  (hi : Function.Injective v) (h : ∀ i, Edge v i (σ i)) (hn : 3 ≤ Fintype.card ι)
  (o : Plane)
local notation "G" => fan hi σ h hn

theorem crossings [DecidableEq ι] (ho : o ∈ interior (G).body) :
    let a := facets G o
    Function.Injective a ∧ (∀ i, a i ≠ 0) ∧
    Jets.NoTriple (fun i => Cyclic.L (a i)) ∧
    (∀ i, 0 < Cyclic.det (a i) (a (σ i))) ∧
    ∀ s : Finset (Finset ι), (∀ t ∈ s, Pairs.Parallel a t) → s.card ≤ Fintype.card ι / 2 := by
  classical
  intro a
  have ht := Lines.dual hi h hn o ho
  have ha := Lines.adjacent hi h hn o ho
  have hm : ∀ i, a i ≠ 0 := by
    intro i he
    have hi' : 0 < Cyclic.det (a i) (a (σ i)) := ha i
    simp [he,Cyclic.det] at hi'
  have hb : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → Cyclic.tri (a i) (a j) (a k) ≠ 0 :=
    fun _ _ _ => Lines.general hi h hn o ho
  refine ⟨?_,hm,Lines.noTriple a hb,ha,Pairs.matching a hm hb⟩
  intro i j e
  by_contra ne
  obtain ⟨y,hy⟩ := ht j
  have hd := hy i ne
  have hx : (G).normal i o = (G).normal j o :=
    plane_ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  simp [hx,dot] at hd

end RoundTwo.Geometry
