import Rigidity
import Weights
import WeightsPeriod

open P2B Module Submodule Set Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace P3
variable {X V : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [MulAction T X] [ContinuousSMul T X] [FaithfulSMul T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
  (A : Atlas T X V) (p : X)
local notation "H" => MulAction.stabilizer T p

theorem jet_fix (v : Fin 3 → ℝ) (e : V)
    (vel : HasDerivAt (fun t => A.c p (orbit v t • p)) e 0) (h : H) :
    jet A p h.val e = e := by
  have co : Continuous (fun t => orbit v t) :=
    continuous_pi fun j => Circle.exp.continuous.comp (by fun_prop)
  have start : orbit v 0 = 1 := by funext j; simp [orbit]
  have mem : ∀ᶠ t in 𝓝 (0:ℝ), orbit v t • p ∈ (A.c p).source :=
    (co.smul continuous_const).continuousAt ((A.c p).open_source.mem_nhds (by
      simpa [start] using A.mem p))
  have df : HasFDerivAt (loc (A.c p) h.val) (jet A p h.val)
      (A.c p (orbit v 0 • p)) := by
    rw [start,one_smul]
    exact (A.diff p h.val h.property).self_of_nhds.hasFDerivAt
  apply (df.comp_hasDerivAt (0:ℝ) vel).unique
  apply vel.congr_of_eventuallyEq
  filter_upwards [mem] with t ht
  change loc (A.c p) h.val (A.c p (orbit v t • p)) = _
  rw [loc,(A.c p).left_inv ht,← mul_smul,mul_comm,mul_smul,show h.val • p = p from h.property]

theorem jet_mul (h k : H) (x : V) :
    jet A p (h*k).val x = jet A p h.val (jet A p k.val x) := by
  let c := A.c p
  have cp : p ∈ c.source := A.mem p
  have eq : loc c k.val (c p) = c p := by
    rw [loc,c.left_inv cp,show k.val • p = p from k.property]
  have df : HasFDerivAt (loc c h.val) (jet A p h.val) (loc c k.val (c p)) := by
    rw [eq]; exact (A.diff p h.val h.property).self_of_nhds.hasFDerivAt
  have dk : HasFDerivAt (loc c k.val) (jet A p k.val) (c p) :=
    (A.diff p k.val k.property).self_of_nhds.hasFDerivAt
  have near : ∀ᶠ y in 𝓝 (c p), k.val • c.symm y ∈ c.source := by
    exact (continuousAt_const.smul (c.continuousAt_symm (c.map_source cp)))
      (c.open_source.mem_nhds (show k.val • c.symm (c p) ∈ c.source by
        rw [c.left_inv cp,show k.val • p = p from k.property]; exact cp))
  have ce : loc c (h*k).val =ᶠ[𝓝 (c p)] loc c h.val ∘ loc c k.val := by
    filter_upwards [near] with y hy
    simp only [loc,Function.comp_apply,c.left_inv hy, Subgroup.coe_mul, mul_smul]
  exact DFunLike.congr_fun ((df.comp (c p) dk).congr_of_eventuallyEq ce).fderiv x

/-- In a chart orthonormal and complex adapted at p only, metric and J
preservation say precisely that the real derivative is unitary. -/
def unitary (D : V →L[ℝ] V) (hn : ∀ v, ‖D v‖ = ‖v‖)
    (hj : ∀ (z : ℂ) v, D (z • v) = z • D v) : V ≃ₗᵢ[ℂ] V :=
  let L : V →ₗᵢ[ℂ] V :=
    { toFun := D
      map_add' := map_add D
      map_smul' := hj
      norm_map' := hn }
  LinearIsometryEquiv.ofSurjective L (LinearMap.injective_iff_surjective.mp L.injective)


set_option maxHeartbeats 1400000
theorem normal (dim : finrank ℂ V = 3) (v : Fin 3 → ℝ) (e : V) (ne : e ≠ 0)
    (vel : HasDerivAt (fun t => A.c p (orbit v t • p)) e 0)
    (hn : ∀ h : H, ∀ x, ‖jet A p h.val x‖ = ‖x‖)
    (hj : ∀ h : H, ∀ (z : ℂ) x, jet A p h.val (z • x) = z • jet A p h.val x) :
    let W := (ℂ ∙ e)ᗮ
    finrank ℂ W = 2 ∧ ∃ D : H → W ≃ₗᵢ[ℂ] W,
      (∀ h x, (D h x : V) = jet A p h.val x) ∧
      (∀ h k x, D (h*k) x = D h (D k x)) ∧
      (∀ x, Continuous (fun h => D h x)) ∧
      (∀ h, (∀ x, D h x = x) → h = 1) := by
  let L := ℂ ∙ e
  let W := Lᗮ
  have ld : finrank ℂ L = 1 := finrank_span_singleton ne
  have wd : finrank ℂ W = 2 := by
    have ht := L.finrank_add_finrank_orthogonal
    unfold W
    omega
  let U := fun h : H => unitary (jet A p h.val) (hn h) (hj h)
  have fix (h : H) (x : V) (hx : x ∈ L) : U h x = x := by
    obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, show U h e = e from jet_fix A p v e vel h]
  have inv (h : H) (x : W) : U h x ∈ W := by
    apply (mem_orthogonal L _).mpr
    intro y hy
    rw [← fix h y hy, LinearIsometryEquiv.inner_map_map]
    exact (mem_orthogonal L _).mp x.property y hy
  let R : H → W →ₗᵢ[ℂ] W := fun h =>
    { toFun := fun x => ⟨U h x,inv h x⟩
      map_add' := fun x y => Subtype.ext (map_add (U h) (x : V) (y : V))
      map_smul' := fun z x => Subtype.ext (map_smul (U h) z (x : V))
      norm_map' := fun x => (U h).norm_map x }
  let D : H → W ≃ₗᵢ[ℂ] W := fun h =>
    LinearIsometryEquiv.ofSurjective (R h) (LinearMap.injective_iff_surjective.mp (R h).injective)
  refine ⟨wd,D,fun _ _ => rfl,fun h k x => Subtype.ext (jet_mul A p h k x),?_,?_⟩
  · intro x
    have ct : Continuous (fun h : H => jet A p h.val) := by
      apply continuous_iff_continuousAt.mpr
      intro h
      exact (A.joint p h.val h.property).comp (f := fun z : H => (A.c p p,z.val))
        (continuousAt_const.prodMk continuous_subtype_val.continuousAt)
    exact (ct.clm_apply (continuous_const (y := (x : V)))).subtype_mk (fun h => inv h x)
  · intro h hh
    apply jet_faithful A p _ h
    · ext x
      obtain ⟨y,hy,z,hz,rfl⟩ := L.exists_add_mem_mem_orthogonal x
      change U h (y+z) = y+z
      rw [map_add,fix h y hy]
      exact congrArg (y + ·) (congrArg Subtype.val (hh ⟨z,hz⟩))
    · intro k hk
      ext x
      change jet A p (k*k).val x = x
      rw [jet_mul A p k k, hk]
      rfl

#check normal
#print axioms normal
end P3
