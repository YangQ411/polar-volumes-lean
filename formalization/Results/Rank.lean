import Results.PentagonGeometry
import Results.HexagonToric
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

noncomputable section
namespace PolarVolumes.Flow
open UnitAddTorus MeasureTheory Set
open scoped Real

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type} [Fintype d]

/-- Time is measured in full turns. The range is unchanged by a common rescaling. -/
def flow (v : d → ℝ) (t : ℝ) : UnitAddTorus d := fun i => ((t * v i : ℝ) : UnitAddCircle)

omit [Fintype d] in
lemma flow_add (v : d → ℝ) (s t : ℝ) : flow v (s+t) = flow v s + flow v t := by
  funext i
  simp [flow,add_mul]

lemma char_translate (n : d → ℤ) (x y : UnitAddTorus d) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,smul_add,
    AddCircle.toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]

lemma char_flow (n : d → ℤ) (v : d → ℝ) (t : ℝ) :
    mFourier n (flow v t) =
      Complex.exp (2 * π * Complex.I * t * (↑(∑ i, (n i : ℝ)*v i) : ℂ)) := by
  simp only [mFourier,ContinuousMap.coe_mk,flow,fourier_coe_apply]
  rw [← Complex.exp_sum, Complex.ofReal_sum,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

lemma char_negative (n : d → ℤ) (v : d → ℝ) (h : ∑ i, (n i : ℝ)*v i ≠ 0) :
    ∃ t, mFourier n (flow v t) = -1 := by
  refine ⟨1 / (2 * ∑ i, (n i : ℝ)*v i), ?_⟩
  rw [char_flow,← Complex.exp_pi_mul_I]
  congr 1
  have hn : (↑(∑ i, (n i : ℝ)*v i) : ℂ) ≠ 0 := by exact_mod_cast h
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp


/-- A continuous function fixed by every time of a nonresonant flow is constant.
Translation by a half-period in each nonzero character kills that mode. -/
lemma invariant_const (v : d → ℝ)
    (h : ∀ n : d → ℤ, n ≠ 0 → ∑ i, (n i : ℝ) * v i ≠ 0)
    (f : C(UnitAddTorus d, ℂ))
    (hf : ∀ t x, f (flow v t + x) = f x) (x y : UnitAddTorus d) :
    f x = f y := by
  have vanish (n : d → ℤ) (hn : n ≠ 0) : mFourierCoeff f n = 0 := by
    obtain ⟨t, ht⟩ := char_negative (-n) v (h _ (neg_ne_zero.mpr hn))
    have he : -mFourierCoeff f n = mFourierCoeff f n := by
      unfold mFourierCoeff
      rw [← integral_neg, ← integral_add_left_eq_self (μ := volume)
        (fun z => mFourier (-n) z • f z) (flow v t)]
      simp only [char_translate,ht,hf,neg_one_mul,neg_smul]
    exact neg_eq_self.mp he
  have hs : Summable (mFourierCoeff f) := (hasSum_single 0 vanish).summable
  have eq (z : UnitAddTorus d) : f z = mFourierCoeff f 0 := by
    have h0 := hasSum_mFourier_series_apply_of_summable hs z
    have h1 := h0.unique (hasSum_single 0 (by
      intro m hm
      rw [vanish m hm,zero_smul]))
    simpa only [mFourier_zero,ContinuousMap.one_apply,smul_eq_mul,mul_one] using h1
  exact (eq x).trans (eq y).symm

/-- A nonresonant direction generates a dense continuous-time flow on the unit torus. -/
theorem dense (v : d → ℝ)
    (h : ∀ n : d → ℤ, n ≠ 0 → ∑ i, (n i : ℝ) * v i ≠ 0) : DenseRange (flow v) := by
  let S := Set.range (flow v)
  let f : C(UnitAddTorus d, ℂ) :=
    ⟨fun x => Metric.infDist x S,Complex.continuous_ofReal.comp (Metric.continuous_infDist_pt S)⟩
  have e (t : ℝ) : (fun x => flow v t + x) '' S = S := by
    ext x
    constructor
    · rintro ⟨_,⟨s,rfl⟩,rfl⟩
      exact ⟨t+s,flow_add v t s⟩
    · rintro ⟨s,rfl⟩
      refine ⟨flow v (s-t),⟨_,rfl⟩,?_⟩
      change flow v t + flow v (s-t) = flow v s
      rw [← flow_add,add_sub_cancel]
  have i (t : ℝ) (x : UnitAddTorus d) : f (flow v t + x) = f x := by
    have a := Metric.infDist_image (t := S) (x := x) (isometry_add_left (flow v t))
    rw [e] at a
    exact congrArg Complex.ofReal a
  intro x
  apply (Metric.mem_closure_iff_infDist_zero (range_nonempty _)).mpr
  have k : Metric.infDist x S = Metric.infDist (flow v 0) S :=
    Complex.ofReal_injective (invariant_const v h f i x (flow v 0))
  exact k.trans (Metric.infDist_zero_of_mem ⟨0,rfl⟩)

abbrev T₂ := UnitAddTorus (Fin 2)
abbrev T₃ := UnitAddTorus (Fin 3)

/-- Pentagon closure for any certified independent coordinates. -/
theorem pentagon_closure (x y : ℝ)
    (h : ∀ a b c : ℚ, (a : ℝ) + b*x + c*y = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    closure (range (flow ![3*x,3*y,(3:ℝ)])) = univ := by
  apply dense_iff_closure_eq.mp
  apply dense
  intro n hn hz
  simp [Fin.sum_univ_succ] at hz
  have he := h (n 2) (n 0) (n 1) (by push_cast; linarith)
  rcases he with ⟨h2,h0,h1⟩
  apply hn
  funext i
  fin_cases i
  · exact_mod_cast (show (n 0 : ℚ) = 0 from h0)
  · exact_mod_cast (show (n 1 : ℚ) = 0 from h1)
  · exact_mod_cast (show (n 2 : ℚ) = 0 from h2)

def diagonal : Set T₃ := {u | u 0 = u 2}
def dup (u : T₂) : T₃ := ![u 0,u 1,u 0]

theorem dup_cont : Continuous dup := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 0

theorem dup_proj (u : T₃) (hu : u ∈ diagonal) : dup ![u 0,u 1] = u := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact hu

/-- The diagonal has the topology of the two-torus. -/
def diagonalHomeomorph : T₂ ≃ₜ diagonal where
  toFun u := ⟨dup u,rfl⟩
  invFun u := ![u.val 0,u.val 1]
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv u := Subtype.ext (dup_proj u.val u.property)
  continuous_toFun := dup_cont.subtype_mk _
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun u : diagonal => u.val 0)
      have h : Continuous (fun a : T₃ => a 0) := continuous_apply _
      exact h.comp (show Continuous (fun u : diagonal => u.val) from continuous_subtype_val)
    · change Continuous (fun u : diagonal => u.val 1)
      have h : Continuous (fun a : T₃ => a 1) := continuous_apply _
      exact h.comp (show Continuous (fun u : diagonal => u.val) from continuous_subtype_val)

/-- Hexagon closure in height-last coordinates. -/
theorem hexagon_closure (t : ℝ) (ht : ∀ q : ℚ, t ≠ q) :
    closure (range (flow ![3,9*t,(3:ℝ)])) = diagonal := by
  have hd : DenseRange (flow ![3,9*t]) := by
    apply dense
    intro n hn hz
    simp [Fin.sum_univ_succ] at hz
    by_cases h : n 1 = 0
    · rw [h] at hz
      simp at hz
      apply hn
      funext i
      fin_cases i
      · exact hz
      · exact h
    · apply ht (-(n 0 : ℚ)/(3*n 1))
      push_cast
      have h' : (n 1 : ℝ) ≠ 0 := by exact_mod_cast h
      rw [eq_div_iff (mul_ne_zero (by norm_num) h')]
      linarith
  have he : dup '' (range (flow ![3,9*t])) = range (flow ![3,9*t,(3:ℝ)]) := by
    rw [← range_comp]
    congr 1
    funext s i
    fin_cases i <;> rfl
  rw [← he]
  apply Subset.antisymm
  · apply closure_minimal
    · rintro z ⟨u,_,rfl⟩
      rfl
    · exact isClosed_eq (continuous_apply 0) (continuous_apply 2)
  · intro u hu
    exact image_closure_subset_closure_image dup_cont ⟨![u 0,u 1],hd _, dup_proj u hu⟩

/-- The covering chart on each unit circle induces a chart on every finite torus. -/
@[instance_reducible] def torusCharts (n : ℕ) : ChartedSpace (Fin n → ℝ) (UnitAddTorus (Fin n)) := by
  letI : ChartedSpace ℝ UnitAddCircle :=
    (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).chartedSpace
      (fun x => QuotientAddGroup.mk_surjective x)
  exact piChartedSpace (fun _ : Fin n => ℝ) (fun _ => UnitAddCircle)

theorem pentagon_charts (x y : ℝ)
    (h : ∀ a b c : ℚ, (a : ℝ) + b*x + c*y = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    Nonempty (ChartedSpace (Fin 3 → ℝ) (closure (range (flow ![3*x,3*y,(3:ℝ)])))) := by
  rw [pentagon_closure x y h]
  let := torusCharts 3
  exact ⟨(Homeomorph.Set.univ T₃).symm.chartedSpace⟩

theorem hexagon_charts (t : ℝ) (ht : ∀ q : ℚ, t ≠ q) :
    Nonempty (ChartedSpace (Fin 2 → ℝ) (closure (range (flow ![3,9*t,(3:ℝ)])))) := by
  rw [hexagon_closure t ht]
  let := torusCharts 2
  exact ⟨diagonalHomeomorph.chartedSpace⟩

/-- Generic free orbit transfer. An injective orbit map of a compact torus into
a Hausdorff space is a closed embedding. -/
theorem orbit_charts {X : Type*} [TopologicalSpace X] [T2Space X]
    (g : T₃ → X) (hg : Continuous g) (hi : Function.Injective g)
    (v : Fin 3 → ℝ) (n : ℕ)
    (h : Nonempty (ChartedSpace (Fin n → ℝ) (closure (range (flow v))))) :
    Nonempty (ChartedSpace (Fin n → ℝ) (closure (range (g ∘ flow v)))) := by
  have hc := hg.isClosedEmbedding hi
  rw [range_comp,hc.closure_image_eq]
  let := h.some
  exact ⟨(hc.toIsEmbedding.homeomorphImage _).chartedSpace⟩

/-- The certified pentagon minimizer generates a dense height-last direction. -/
theorem pentagon_minimizer :
    ∃ z ∈ interior PentagonGeometry.fan.body,
      IsMinOn PentagonGeometry.fan.polarArea (interior PentagonGeometry.fan.body) z ∧
      closure (range (flow ![3*z 0,3*z 1,(3:ℝ)])) = univ ∧
      Nonempty (ChartedSpace (Fin 3 → ℝ)
        (closure (range (flow ![3*z 0,3*z 1,(3:ℝ)])))) := by
  obtain ⟨z,hz,_,_,_,_,hm,indep,_⟩ := PentagonGeometry.attained
  exact ⟨z,hz,fun w hw => (hm w hw).1,pentagon_closure _ _ indep,pentagon_charts _ _ indep⟩

/-- The certified historical hexagon minimizer gives exactly the diagonal subtorus. -/
theorem hexagon_minimizer :
    ∃ t : ℝ, t ∈ Ioo (0 : ℝ) 1 ∧ HexagonExact.poly t = 0 ∧
      ![1,3*t] ∈ interior HexagonFan.fan.body ∧
      IsMinOn HexagonFan.fan.polarArea (interior HexagonFan.fan.body) ![1,3*t] ∧
      closure (range (flow ![3,9*t,(3:ℝ)])) = diagonal ∧
      Nonempty (ChartedSpace (Fin 2 → ℝ)
        (closure (range (flow ![3,9*t,(3:ℝ)])))) := by
  obtain ⟨t,ht,_,he,hz,hv,hm⟩ := HexagonExact.polarMinimum.1
  have hi := HexagonToric.irrationalRoot t he
  refine ⟨t,ht,he,hz,?_,hexagon_closure _ hi,hexagon_charts _ hi⟩
  intro w hw
  change HexagonFan.fan.polarArea ![1,3*t] ≤ HexagonFan.fan.polarArea w
  rw [hv]
  exact (hm w hw).1

#print axioms dense
#print axioms pentagon_closure
#print axioms hexagon_closure
#print axioms diagonalHomeomorph
#print axioms pentagon_charts
#print axioms hexagon_charts
#print axioms orbit_charts
#print axioms pentagon_minimizer
#print axioms hexagon_minimizer
end PolarVolumes.Flow

