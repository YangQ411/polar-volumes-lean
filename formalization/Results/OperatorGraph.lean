import Results.GraphInverse

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Set Filter Transverse ContinuousLinearMap
open scoped Topology ContDiff RealInnerProductSpace

variable {K : Set Plane} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [CompleteSpace B]

def PullbackOperator (K : Set Plane) (φ : Plane → ℝ) (p : Plane → Plane)
    (D : tests → L K ℝ) : Prop :=
  ∀ u : tests, ∀ᵐ x ∂(volume : Measure Plane),
    (D u) (p x) = ((Gap.hm φ x)⁻¹ * Gap.hm (u.val ∘ p) x).trace

variable (hk : IsCompact K) (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B) (hw : Continuous W)

def WeakGraph (x : space hk W hw) (G : L K ℝ) : Prop :=
  ∀ v : tests, -energy (J hk W hw) x (test (A hk) (derivL W hk hw) v) = ⟪G,A hk v⟫

def Approximation (D : tests → L K ℝ) : Prop :=
  ∀ x G, WeakGraph hk W hw x G → ∃ u : ℕ → tests,
    Tendsto (fun n => test (A hk) (derivL W hk hw) (u n)) atTop (𝓝 x) ∧
    Tendsto (fun n => A hk (u n)) atTop (𝓝 (J hk W hw x)) ∧
    Tendsto (fun n => D (u n)) atTop (𝓝 G)

def TestGraph (D : tests → L K ℝ) : Prop :=
  ∀ u : tests, WeakGraph hk W hw (test (A hk) (derivL W hk hw) u) (D u)

def resolvent : L K ℝ →L[ℝ] space hk W hw :=
  letI : CompleteSpace (space hk W hw) :=
    Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe
  adjoint (J hk W hw)

theorem resolvent_inner (h : L K ℝ) (v : space hk W hw) :
    ⟪resolvent hk W hw h,v⟫ = ⟪h,J hk W hw v⟫ := by
  let : CompleteSpace (space hk W hw) :=
    Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe
  exact adjoint_inner_left _ _ _

theorem weakGraph_iff_resolvent (x : space hk W hw) (G : L K ℝ) :
    WeakGraph hk W hw x G ↔ x = resolvent hk W hw (J hk W hw x - G) := by
  let r := resolvent hk W hw (J hk W hw x - G)
  have he (v : tests) :
      ⟪r, test (A hk) (derivL W hk hw) v⟫ = ⟪J hk W hw x,A hk v⟫ - ⟪G,A hk v⟫ := by
    rw [show r = _ from rfl,resolvent_inner,inner_sub_left]
    rfl
  constructor
  · intro h
    apply ext_inner_right ℝ
    intro y
    have hc : IsClosed {w : space hk W hw | ⟪x,w⟫ = ⟪r,w⟫} :=
      isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    refine closure_minimal ?_ hc (dense (A hk) (derivL W hk hw) y)
    rintro _ ⟨u,rfl⟩
    change ⟪x,test (A hk) (derivL W hk hw) u⟫ = ⟪r,test (A hk) (derivL W hk hw) u⟫
    rw [he]
    have hu := h u
    change -(⟪x,test (A hk) (derivL W hk hw) u⟫ - ⟪J hk W hw x,A hk u⟫) = _ at hu
    linarith only [hu]
  · intro h v
    have hv := he v
    rw [show r = x from h.symm] at hv
    change -(⟪x,test (A hk) (derivL W hk hw) v⟫ - ⟪J hk W hw x,A hk v⟫) = _
    linarith only [hv]

theorem weakGraph_all {x : space hk W hw} {G : L K ℝ} (h : WeakGraph hk W hw x G)
    (y : space hk W hw) : -energy (J hk W hw) x y = ⟪G,J hk W hw y⟫ := by
  have hh := congrArg (fun z : space hk W hw => inner ℝ z y)
    ((weakGraph_iff_resolvent hk W hw x G).mp h)
  rw [resolvent_inner,inner_sub_left] at hh
  unfold energy
  linarith only [hh]

theorem approximation_iff_dense (D : tests → L K ℝ) (hs : TestGraph hk W hw D) :
    Approximation hk W hw D ↔ DenseRange (fun u => A hk u - D u) := by
  constructor
  · intro he h
    let x := resolvent hk W hw h
    have hh : WeakGraph hk W hw x (J hk W hw x - h) := by
      rw [weakGraph_iff_resolvent,sub_sub_cancel]
    obtain ⟨u,_,h₁,h₂⟩ := he _ _ hh
    have ht := h₁.sub h₂
    rw [sub_sub_cancel] at ht
    exact mem_closure_iff_seq_limit.mpr ⟨_,fun n => mem_range_self (u n),ht⟩
  · intro hd x G hg
    obtain ⟨v,hv,hv'⟩ := mem_closure_iff_seq_limit.mp (hd (J hk W hw x - G))
    choose u hu using hv
    have h₀ : Tendsto (fun n => test (A hk) (derivL W hk hw) (u n)) atTop (𝓝 x) := by
      have h := ((resolvent hk W hw).continuous.tendsto _).comp hv'
      rw [← (weakGraph_iff_resolvent hk W hw x G).mp hg] at h
      apply h.congr'
      refine Eventually.of_forall fun n => ?_
      rw [Function.comp_apply,← hu n]
      exact ((weakGraph_iff_resolvent hk W hw _ _).mp (hs (u n))).symm
    have h₁ : Tendsto (fun n => A hk (u n)) atTop (𝓝 (J hk W hw x)) :=
      ((J hk W hw).continuous.tendsto _).comp h₀
    refine ⟨u,h₀,h₁,?_⟩
    have ht := h₁.sub hv'
    rw [sub_sub_cancel] at ht
    apply ht.congr'
    refine Eventually.of_forall fun n => ?_
    change A hk (u n) - v n = D (u n)
    rw [← hu n]
    exact sub_sub_cancel _ _

#print axioms weakGraph_iff_resolvent
#print axioms weakGraph_all
#print axioms approximation_iff_dense
end PolarVolumes.Linearization.Model