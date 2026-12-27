import Results.CanonicalNormalized

noncomputable section
namespace PolarVolumes.Analytic.Patch
open Set Moment ConeHessian
open PentagonToric (Vec)
open scoped Classical ContDiff Topology ComplexOrder
variable {ι : Type} {v : ι → Vec} (P Q : Patch v)

/-- A germ in the full complex chart agreeing with the specified torus potential. -/
def LocalPotential (P : Patch v) (f : Space → ℝ) : Prop :=
  ∀ z ∈ cylinder, ∃ F : W → ℝ, ContDiffAt ℝ ∞ F z ∧
    ∀ᶠ y in 𝓝 z, ∀ w : W, P.expo w = y → F y = f (Levi.logReal w)

def LocalValue (P : Patch v) (f : Space → ℝ) (F : W → ℝ) (z : W) : Prop :=
  ContinuousAt F z ∧ ∀ᶠ y in 𝓝 z, ∀ w : W, P.expo w = y → F y = f (Levi.logReal w)

variable [Fintype ι] {f : Space → ℝ}

theorem transition_expo (w : W) : P.transition Q (P.expo w) = Q.expo w := by
  have h : P.write (P.expo w) = Q.write (Q.expo w) :=
    Subtype.ext (funext fun a => (P.expo_character w a).trans (Q.expo_character w a).symm)
  rw [transition,h,Q.read_write _ (Q.expo_torus w 2)]

theorem value_eq {z : W} (hz : z ∈ P.overlap Q) {F G : W → ℝ}
    (hF : P.LocalValue f F z) (hG : Q.LocalValue f G (P.transition Q z)) :
    F z = G (P.transition Q z) := by
  let _ : (𝓝[torus] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_torus z)
  have ht := (P.analytic_transition Q z hz).continuousAt
  have he : F =ᶠ[𝓝[torus] z] (G ∘ P.transition Q) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hF.2,
      mem_nhdsWithin_of_mem_nhds (ht.eventually hG.2)] with y hy h₁ h₂
    obtain ⟨w,rfl⟩ := P.expo_onto hy
    exact (h₁ w rfl).trans (h₂ w (P.transition_expo Q w).symm).symm
  exact tendsto_nhds_unique (hF.1.continuousWithinAt.congr' he)
    (hG.1.comp ht).continuousWithinAt

/-- The value is independent of both the chosen patch and local extension. -/
def Value (f : Space → ℝ) (x : target v) (r : ℝ) : Prop :=
  ∃ P : Patch v, x ∈ P.source ∧ ∃ F, P.LocalValue f F (P.read x) ∧ F (P.read x) = r

theorem unique_value {x : target v} {r s : ℝ} (h : Value f x r) (k : Value f x s) :
    r = s := by
  obtain ⟨P,hx,F,hF,rfl⟩ := h
  obtain ⟨Q,hy,G,hG,rfl⟩ := k
  have hz : P.read x ∈ P.overlap Q := ⟨hx,by
    change P.write (P.read x) ∈ Q.source
    rw [P.write_read x hx]
    exact hy⟩
  have e : P.transition Q (P.read x) = Q.read x := by rw [transition,P.write_read x hx]
  rw [← e] at hG ⊢
  exact P.value_eq Q hz hF hG

theorem glue (cov : Covering v) (h : ∀ P : Patch v, P.LocalPotential f) :
    ∃ Φ : target v → ℝ, (∀ w : W, ∀ y : target v,
      (∀ a, y.val a = χ (uniformize w) a.val) → Φ y = f (Levi.logReal w)) ∧
      ∀ P : Patch v, ∀ z ∈ cylinder, ContDiffAt ℝ ∞ (Φ ∘ P.write) z := by
  have existsValue (x : target v) : ∃ r, Value f x r := by
    obtain ⟨P,hx⟩ := cov x
    obtain ⟨F,hF,hg⟩ := h P (P.read x) hx
    exact ⟨_,P,hx,F,⟨hF.continuousAt,hg⟩,rfl⟩
  choose Φ hv using existsValue
  refine ⟨Φ,?_,?_⟩
  · intro w y hy
    obtain ⟨P,hP,F,hF,he⟩ := hv y
    have e : P.expo w = P.read y := by
      have hy' : y = P.write (P.expo w) :=
        Subtype.ext (funext fun a => (hy a).trans (P.expo_character w a).symm)
      rw [hy',P.read_write _ (P.expo_torus w 2)]
    exact he.symm.trans (hF.2.self_of_nhds w e)
  intro P z hz
  obtain ⟨F,hF,hg⟩ := h P z hz
  apply hF.congr_of_eventuallyEq
  have hc := (hF.of_le (m:=1) (by simp)).eventually (by simp)
  filter_upwards [hc,hg.eventually_nhds,open_cylinder.eventually_mem hz] with y hy hgy hcy
  apply unique_value (hv (P.write y))
  refine ⟨P,P.chart.map_target hcy,F,?_⟩
  rw [P.read_write _ hcy]
  exact ⟨⟨hy.continuousAt,hgy⟩,rfl⟩

theorem unique_extension (cov : Covering v) (Φ Ψ : target v → ℝ)
    (hΦ : ∀ P : Patch v, ∀ z ∈ cylinder, ContinuousAt (Φ ∘ P.write) z)
    (hΨ : ∀ P : Patch v, ∀ z ∈ cylinder, ContinuousAt (Ψ ∘ P.write) z)
    (he : ∀ P : Patch v, ∀ w : W, Φ (P.write (P.expo w)) = Ψ (P.write (P.expo w))) :
    Φ = Ψ := by
  funext x
  obtain ⟨P,hx⟩ := cov x
  let z := P.read x
  let _ : (𝓝[torus] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_torus z)
  have h : (Φ ∘ P.write) =ᶠ[𝓝[torus] z] (Ψ ∘ P.write) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨w,rfl⟩ := P.expo_onto hy
    exact he P w
  have ht := tendsto_nhds_unique ((hΦ P z hx).continuousWithinAt.congr' h)
    (hΨ P z hx).continuousWithinAt
  simpa only [Function.comp_apply,z,P.write_read x hx] using ht

open Area Transverse Levi

theorem glue_transfer {U : Set Plane} (S : Solution U) (b : Plane)
    (cov : Covering v) (h : ∀ P : Patch v, P.LocalPotential (cone b S.potential)) :
    ∃ Φ : target v → ℝ, (∀ w : W, ∀ y : target v,
      (∀ a, y.val a = χ (uniformize w) a.val) →
        Φ y = cone b S.potential (logReal w)) ∧
      ∀ P : Patch v, ∀ z ∈ cylinder, let F := Φ ∘ P.write
        ContDiffAt ℝ ∞ F z ∧
        extDeriv (normalizedOmega F) z = 0 ∧
        (∀ u v, normalizedOmega F z ![u,Complex.I • v] = normalizedMetric F z u v) ∧
        (∀ u : W, u ≠ 0 → 0 < normalizedMetric F z u u ∧
          0 < normalizedOmega F z ![u,Complex.I • u]) ∧
        density F z = 1 ∧ (matrix F z).PosDef ∧ ∀ u v, ricci F z u v = 0 := by
  obtain ⟨Φ,he,hs⟩ := glue cov h
  exact ⟨Φ,he,fun P z hz => ⟨hs P z hz, P.normalized_transfer S b Φ he (hs P) z hz⟩⟩

end PolarVolumes.Analytic.Patch
