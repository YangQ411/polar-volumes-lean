import Results.PatchBasis
import Results.LogExtension
import Results.CanonicalScaling

noncomputable section
namespace PolarVolumes.Analytic.Patch
open Moment ConeHessian Area Transverse Levi Filter Set
open PentagonToric (Vec)
open scoped ContDiff Topology ComplexOrder
variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {F : Fan ι} {z : Plane}

/-- Consequences on the actual punctured toric variety. No intrinsic Ricci-tensor
calculation, volume identification or compactness of this section is encoded. -/
def ChartConclusion (v : ι → Vec) (b : Plane) (S : Solution (interior (body v b))) : Prop :=
  ∃ Φ : target v → ℝ, (∀ x, 0 < Φ x) ∧
    (∀ t : Reduction.T, ∀ x, Φ (twist t x) = Φ x) ∧
    (∀ s : ℝ, ∀ x, Φ (radial b s x) = Real.exp (2*s) * Φ x) ∧
    (∀ x, ∃! s : ℝ, 2 * Φ (radial b s x) = 1) ∧
    (∀ w : W, ∀ y : target v, (∀ a, y.val a = χ (uniformize w) a.val) →
      Φ y = cone b S.potential (logReal w)) ∧
    ∀ P : Patch v, ∀ a ∈ cylinder, let H := Φ ∘ P.write
      ContDiffAt ℝ ∞ H a ∧
      extDeriv (normalizedOmega H) a = 0 ∧
      (∀ u w, normalizedOmega H a ![u,Complex.I • w] = normalizedMetric H a u w) ∧
      (∀ u : W, u ≠ 0 → 0 < normalizedMetric H a u u ∧
        0 < normalizedOmega H a ![u,Complex.I • u]) ∧
      density H a = 1 ∧ (matrix H a).PosDef ∧ ∀ u w, ricci H a u w = 0

theorem from_compact (hh : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
    (height : ∀ i, (v i).2.2 = 1) (cov : Covering v)
    (hz : z ∈ interior F.body) (d : Label.Data v F z) :
    ChartConclusion v z (d.primal hz hh height) := by
  let S := d.primal hz hh height
  let f := cone z S.potential
  have hp (P : Patch v) (a : W) (ha : a ∈ cylinder) :
      ∃ g : W → ℝ, 0 < g a ∧ ContDiffAt ℝ ∞ g a ∧
        ∀ᶠ y in 𝓝 a, ∀ w, P.expo w = y → g y = f (logReal w) := by
    obtain ⟨U,e₀,e₁,hq,hr⟩ := P.basis_exists hh hz
    exact P.local_from_data U hh e₀ e₁ d hz hq hr a ha
  have loc (P : Patch v) : P.LocalPotential f := by
    intro a ha
    obtain ⟨g,_,cg,hg⟩ := hp P a ha
    exact ⟨g,cg,hg⟩
  obtain ⟨Φ,ht,hs,he,hc⟩ := scaling_transfer S z cov loc
  have pos (x : target v) : 0 < Φ x := by
    obtain ⟨P,hx⟩ := cov x
    obtain ⟨g,hg,cg,ag⟩ := hp P (P.read x) hx
    have hv : Value f x (Φ x) := by
      refine ⟨P,hx,Φ ∘ P.write,⟨(hc P _ hx).1.continuousAt,?_⟩,?_⟩
      · refine Eventually.of_forall fun y w hw => ?_
        subst y
        exact he w _ (P.expo_character w)
      · simp only [Function.comp_apply,P.write_read x hx]
    rwa [unique_value hv (show Value f x (g (P.read x)) from
      ⟨P,hx,g,⟨cg.continuousAt,ag⟩,rfl⟩)]
  refine ⟨Φ,pos,ht,hs,?_,he,hc⟩
  intro x
  have h (s : ℝ) : 2 * Φ (radial z s x) = 1 ↔ s = -Real.log (2*Φ x)/2 := by
    rw [hs,show 2 * (Real.exp (2*s) * Φ x) = Real.exp (2*s) * (2*Φ x) by ring,
      ← eq_div_iff (show 2 * Φ x ≠ 0 by have := pos x; positivity),one_div,
      ← Real.exp_log (show 0 < 2 * Φ x by have := pos x; positivity),
      ← Real.exp_neg,Real.exp_injective.eq_iff]
    rw [Real.log_exp]
    constructor <;> intro e <;> linarith
  exact ⟨_,(h _).mpr rfl,fun s h' => (h s).mp h'⟩

theorem pentagon_chart (hz : z ∈ interior PentagonGeometry.fan.body)
    (d : Label.Data PentagonToric.ray PentagonGeometry.fan z) :
    ChartConclusion PentagonToric.ray z (d.primal hz GoodCone.Pentagon.dual_eq PentagonToric.height_one) ∧
    Comparison.Statement PentagonGeometry.fan z 3 11 univ ∧
    ReebSlice.Minimizes PentagonToric.ray (Comparison.direction z) :=
  ⟨from_compact GoodCone.Pentagon.dual_eq PentagonToric.height_one Pentagon.covered hz d,(Label.pentagon d hz).2⟩

theorem hexagon_chart (hz : z ∈ interior HexagonFan.fan.body)
    (d : Label.Data HexagonToric.ray HexagonFan.fan z) :
    ChartConclusion HexagonToric.ray z (d.primal hz GoodCone.Hexagon.dual_eq HexagonToric.height_one) ∧
    ∃ t ∈ Ioo (0:ℝ) 1, HexagonExact.poly t = 0 ∧ z = ![1,3*t] ∧
      Comparison.Statement HexagonFan.fan z 2 3 Flow.diagonal ∧
      ReebSlice.Minimizes HexagonToric.ray ![3,9*t,3] :=
  ⟨from_compact GoodCone.Hexagon.dual_eq HexagonToric.height_one Hexagon.covered hz d,(Label.hexagon d hz).2⟩

#print axioms pentagon_chart
#print axioms hexagon_chart
end PolarVolumes.Analytic.Patch
