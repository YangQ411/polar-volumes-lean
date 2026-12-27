import Toric.Reeb
import Results.GeneralRank

/-! The prescribed effective action, its free locus and the actual Reeb orbit closure. -/
noncomputable section
namespace Strengthening
open P3A P2B P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set Filter Topology Geo Geo.Forward Geo.Transport
open PolarVolumes.Reduction.Patch (Coord)
open PolarVolumes.GeneralRank
open scoped Real
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 900000
set_option maxRecDepth 3500

section
variable {Y : Type} [TopologicalSpace Y] [MulAction T Y]
  {f : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}

/-- Every neighborhood meets the strict locus. Use the open orbit map to lift
a nearby point along the segment toward a fixed strict point. -/
theorem strict_principal (p : Stratified f b W) :
    IsOpen (f ⁻¹' strict W) ∧ Dense (f ⁻¹' strict W) ∧
    ∀ y, y ∈ f ⁻¹' strict W ↔ MulAction.stabilizer T y = ⊥ := by
  refine ⟨(open_strict W).preimage p.link.continuous, ?_, fun y =>
    (p.interiorLink _ (mem_range_self y)).symm.trans (p.interior y)⟩
  obtain ⟨z,hz,_,hi⟩ := p.full
  rw [p.interiorCone] at hi
  intro y
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (p.link.nhds hU)
  let F := fun t : ℝ => (1-t) • f y + t • z
  have hc : Continuous F := by unfold F; fun_prop
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), F t ∈ V := by
    apply mem_nhdsWithin_of_mem_nhds
    exact hc.continuousAt (show V ∈ 𝓝 (F 0) by simpa [F] using hV)
  have lt : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,htv,ht,ht0⟩ := (ev.and (lt.and self_mem_nhdsWithin)).exists
  have hpos : 0 < t := ht0
  have hmem : F t ∈ range f :=
    p.link.convex (mem_range_self y) hz (sub_nonneg.mpr ht.le) hpos.le (sub_add_cancel _ _)
  obtain ⟨x,hx,he⟩ := hsub ⟨htv,hmem⟩
  refine ⟨x,hx,?_⟩
  change f x ∈ strict W
  rw [he]
  intro n hn
  change 0 < (1-t) * (f y) (ivec n) + t * z (ivec n)
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr ht.le) (((p.labels n).mp hn).2 _ (mem_range_self _)))
    (mul_pos hpos (hi n hn))

omit [TopologicalSpace Y] in
theorem injective_on_free {y : Y} (hy : MulAction.stabilizer T y = ⊥) :
    Function.Injective (fun t : T => t • y) := by
  intro t s he
  have hm : s⁻¹*t ∈ MulAction.stabilizer T y := by
    change (s⁻¹*t) • y = y
    rw [mul_smul, show t • y = s • y from he,inv_smul_smul]
  rw [hy,Subgroup.mem_bot,inv_mul_eq_one] at hm
  exact hm.symm
end

theorem time_change (b : E 3) (t : ℝ) :
    radians (t • b) = Flow.flow b (t/(2*π)) := by
  funext i
  change ((1/(2*π) * (t * b i) : ℝ) : UnitAddCircle) = ((t/(2*π) * b i : ℝ) : UnitAddCircle)
  congr 1
  ring

/-- A torus chart model of the closure on the link, with its real dimension. -/
def OrbitTorus (n : ℕ) {Y : Type} [TopologicalSpace Y] (γ : ℝ → Y) : Prop :=
  Nonempty (UnitAddTorus (Fin n) ≃ₜ ↥(closure (range γ))) ∧
  Nonempty (ChartedSpace (Fin n → ℝ) ↥(closure (range γ))) ∧
  Module.finrank ℝ (Fin n → ℝ) = n

theorem orbit_model {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (b : E 3) (f : Reduction.T → Y) (hf : Continuous f) (hi : Function.Injective f) :
    OrbitTorus (rankQ b) (fun t : ℝ => f (radians (t • b))) := by
  have e : range (fun t : ℝ => f (radians (t • b))) = range (f ∘ Flow.flow b) := by
    ext y
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t/(2*π),by simp only [Function.comp_apply,time_change]⟩
    · rintro ⟨t,rfl⟩
      exact ⟨t*(2*π),by simp only [Function.comp_apply,time_change,mul_div_cancel_right₀ _ (show (2:ℝ)*π ≠ 0 by positivity)]⟩
  unfold OrbitTorus
  rw [e]
  let := Flow.torusCharts (rankQ b)
  have h := realized_rank b f hf hi
  exact ⟨h,⟨h.some.chartedSpace⟩,by simp⟩

variable {k : ℕ} {M J : Type} [TopologicalSpace M] [MeasurableSpace M]
  [ChartedSpace Coord M] {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : E 3}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form}

/-- The specified chartwise Reeb vector field generates the radian flow.
The open dense set is the entire free locus of the given action. -/
def GenericRank (D : J → OpenPartialHomeomorph M Coord) (ξ : J → Domain → Domain)
    (a : C(Reduction.T,C(M,M))) (b : E 3) (n : ℕ) : Prop :=
  (∀ t : ℝ, radians (t • b) = Flow.flow b (t/(2*π))) ∧
  (∀ s, (∀ p, a (radians s) p = p) ↔ ∀ i, ∃ k : ℤ, s i = 2*π*k) ∧
  (∀ i (p : M) (s : ℝ), a (radians (s • b)) p ∈ (D i).source →
    let γ := fun t : ℝ => modelEquiv (D i (a (radians (t • b)) p))
    HasDerivAt γ (ξ i (γ s)) s) ∧
  ∃ U : Set M, IsOpen U ∧ Dense U ∧
    (∀ p, p ∈ U ↔ Function.Injective (fun t => a t p)) ∧
    ∀ p ∈ U, IsClosedEmbedding (fun t => a t p) ∧
      OrbitTorus n (fun t : ℝ => a (radians (t • b)) p)

theorem generic_rank (he : Eligible k D g ξ η a b ν) :
    GenericRank D ξ a b (rankQ b) := by
  obtain ⟨h,d,_⟩ := he
  let _ := h.action
  let _ := h.coneAction
  let _ := h.t2
  let _ := h.compact
  obtain ⟨W,H⟩ := (linkReduction h d).1
  obtain ⟨ho,hd,free⟩ := strict_principal H.out.link
  let U := (h.μ d ∘ inclusion) ⁻¹' strict W
  have inj (p : M) (hp : p ∈ U) : Function.Injective (fun t => a t p) := by
    have hi := injective_on_free ((free p).mp hp)
    intro t s he
    apply radiansEquiv.injective
    apply hi
    simpa only [h.action_smul,Homeomorph.symm_apply_apply] using he
  refine ⟨time_change b,h.torus.2.2.2.2.1,h.torus.2.2.2.2.2.1,U,ho,hd,?_,?_⟩
  · intro p
    refine ⟨inj p,fun hi => (free p).mpr ?_⟩
    apply eq_bot_iff.mpr
    intro t ht
    change t • p = p at ht
    rw [h.action_smul] at ht
    apply Subgroup.mem_bot.mpr
    apply radiansEquiv.symm.injective
    rw [symm_one]
    exact hi (ht.trans (h.torus.2.2.1 p).symm)
  · intro p hp
    have hc : Continuous (fun t => a t p) := a.continuous.eval continuous_const
    exact ⟨hc.isClosedEmbedding (inj p hp),orbit_model b _ hc (inj p hp)⟩

end Strengthening
