import Results.FMetricLift
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000
variable {U : Patch}


def agrees {V : Patch} (h : U.dom ⊆ V.dom) (f : Fn U) (g : Fn V) : Prop :=
  ∀ x : U.dom, ev x f = ev ⟨x,h x.property⟩ g

theorem agrees.wirtinger {V : Patch} {h : U.dom ⊆ V.dom} {f : Fn U} {g : Fn V}
    (e : agrees h f g) (i : Ix) (z : ℂ) : agrees h (wir i z f) (wir i z g) := by
  intro x
  have eq : fn f =ᶠ[𝓝 (x:Z4)] fn g := by
    filter_upwards [U.op.mem_nhds x.property] with y hy
    exact ((ev_fn ⟨y,hy⟩ f).symm.trans (e ⟨y,hy⟩)).trans (ev_fn _ g)
  simp only [wir_apply,map_add,map_mul,ev_part,ev_cn]
  rw [eq.fderiv_eq]

theorem fixed_bound {V : Patch} {x : Z4} (hx : x ∈ V.dom) {I : Type} [Fintype I]
    (f : I → Fn V) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in 𝓝 x, ∀ i, ‖fn (f i) y‖ ≤ K := by
  let K := (∑ i, ‖fn (f i) x‖) + 1
  have hpos : 0 < K := by unfold K; positivity
  refine ⟨K,hpos,eventually_all.mpr fun i => ?_⟩
  have hlt : ‖fn (f i) x‖ < K :=
    (Finset.single_le_sum (f:=fun i => ‖fn (f i) x‖) (fun _ _ => norm_nonneg _)
       (Finset.mem_univ i)).trans_lt (lt_add_one _)
  exact ((reg _ hx).continuousAt.norm.eventually (Iio_mem_nhds hlt)).mono (fun _ hy => le_of_lt hy)

theorem fixed_derivatives {V : Patch} {x : Z4} (hx : x ∈ V.dom) (u : Z4 → ℝ)
    (hu : ∀ y ∈ V.dom, ContDiffAt ℝ ∞ u y) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in 𝓝 x, ∀ {U : Patch} (h : U.dom ⊆ V.dom) (hy : y ∈ U.dom),
      ∀ i j k, let f := rlift u (U:=U) (fun z hz => hu z (h hz))
        ‖ev ⟨y,hy⟩ (B i (D j f))‖ ≤ K ∧ ‖ev ⟨y,hy⟩ (D k (B i (D j f)))‖ ≤ K := by
  let g : Fn V := rlift u hu
  obtain ⟨M,hM,HM⟩ := fixed_bound (V:=V) hx (fun p : Ix × Ix => B p.1 (D p.2 g))
  obtain ⟨N,hN,HN⟩ := fixed_bound (V:=V) hx (fun p : Ix × Ix × Ix => D p.2.2 (B p.1 (D p.2.1 g)))
  refine ⟨M+N,add_pos hM hN,?_⟩
  filter_upwards [HM,HN] with y hy₁ hy₂
  intro U h hy i j k f
  have e : agrees h f g := fun _ => rfl
  have e₂ := (e.wirtinger j (-Complex.I)).wirtinger i Complex.I
  have e₃ := e₂.wirtinger k (-Complex.I)
  constructor
  · rw [B,D,e₂ ⟨y,hy⟩,ev_fn]
    exact (hy₁ (i,j)).trans (le_add_of_nonneg_right hN.le)
  · simp only [B,D,e₃ ⟨y,hy⟩,ev_fn]
    exact (hy₂ (i,j,k)).trans (le_add_of_nonneg_left hM.le)

#print axioms fixed_derivatives
end PolarVolumes.LocalLift.Calabi