import Geo.Germ
noncomputable section
open P2B P3A P3 Set Filter Topology Module
namespace Geo
set_option maxHeartbeats 3000000
theorem tangent (b u : E 3) (v : P6.Dual) {O : Set P6.Dual} (h : O ∈ 𝓝 v) :
    ∃ z ∈ O, z ≠ v ∧ z b = v b ∧ z u = v u := by
  let L : P6.Dual →ₗ[ℝ] ℝ × ℝ := {
    toFun x := (x b, x u)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hd : finrank ℝ P6.Dual = 3 := by
    let e : (E 3 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] P6.Dual := LinearMap.toContinuousLinearMap
    rw [← e.finrank_eq, Module.finrank_linearMap]
    simp [E]
  have hn : LinearMap.ker L ≠ ⊥ := by
    intro he
    have ht := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    simp [hd,Module.finrank_prod] at ht
  obtain ⟨w,hw,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hb : w b = 0 := congrArg Prod.fst (show L w = 0 from hw)
  have hu : w u = 0 := congrArg Prod.snd (show L w = 0 from hw)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), v + t • w ∈ O := by
    have hc : Continuous (fun t : ℝ => v + t • w) := by fun_prop
    exact hc.continuousWithinAt (by simpa using h)
  obtain ⟨t,ht',hp⟩ := (ht.and self_mem_nhdsWithin).exists
  exact ⟨_,ht',fun e => (smul_ne_zero (ne_of_gt hp) ne) (add_eq_left.mp e),
    by simp [hb],by simp [hu]⟩

variable {Y X : Type*} [TopologicalSpace Y] [MulAction T Y] [TopologicalSpace X]
    [MulAction T X] {b : E 3} {M : X → P6.Dual} {i : Y → X}

structure Level (i : Y → X) (M : X → P6.Dual) (b : E 3) where
  pr : X → Y
  hi : Continuous i
  hp : Continuous pr
  left : Function.LeftInverse pr i
  unit : ∀ y, M (i y) b = 1/2
  right : ∀ x, M x b = 1/2 → i (pr x) = x
  compat : ∀ (g : T) y, i (g • y) = g • i y
  inv : ∀ (g : T) x, M (g • x) = M x
  cont : Continuous M

theorem neighborhood [ContinuousSMul T X] [ContinuousSMul T Y] (a : Level i M b) {y : Y} {U : Set X}
    (ho : IsOpen U) (hy : i y ∈ U) (stable : ∀ g : T, MapsTo (fun x => g • x) U U)
    (fiber : ∀ x ∈ U, ∀ z ∈ U, M x = M z → ∃ g : T, g • x = z)
    (W : Finset (Z 3)) (bound : ∀ x ∈ U, positive W (M x))
    (label : ∀ n ∈ W, Primitive n ∧ M (i y) (ivec n) = 0 ∧ W = {n})
    (s : P6.Dual → X) 
    (valid : ∀ᶠ v in 𝓝 (M (i y)), positive W v → s v ∈ U ∧ M (s v) = v ∧ ContinuousAt s v) :
    ∃ q : Germ (M ∘ i) b y, q.W = W ∧ q.U ⊆ i ⁻¹' U := by
  obtain ⟨δ,hδ,hv⟩ := Metric.mem_nhds_iff.mp valid
  let O := Metric.ball (M (i y)) δ
  let f := M ∘ i
  have hc : Continuous f := a.cont.comp a.hi
  let A := i ⁻¹' U ∩ f ⁻¹' O
  have hO : IsOpen O := Metric.isOpen_ball
  have hA : IsOpen A := (ho.preimage a.hi).inter (hO.preimage hc)
  have fy : f y ∈ O := Metric.mem_ball_self hδ
  have im : f '' A = O ∩ slice b W := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx.2,a.unit x,bound _ hx.1⟩
    · rintro ⟨h,hb,hw⟩
      obtain ⟨mem,eq,_⟩ := hv h hw
      have ht := a.right _ (eq.symm ▸ hb : M (s v) b = 1/2)
      have he : f (a.pr (s v)) = v := by rw [show f = M ∘ i from rfl,Function.comp_apply,ht,eq]
      exact ⟨_,⟨show i (a.pr (s v)) ∈ U by rwa [ht],show f (a.pr (s v)) ∈ O by rwa [he]⟩,he⟩
  have orbit (x) (hx : x ∈ A) : A ∩ f ⁻¹' {f x} = range (fun g : T => g • x) := by
    ext z
    constructor
    · rintro ⟨hz,eq⟩
      obtain ⟨g,hg⟩ := fiber _ hx.1 _ hz.1 (Eq.symm (show f z = f x from eq))
      exact ⟨g,a.left.injective ((a.compat g x).trans hg)⟩
    · rintro ⟨g,rfl⟩
      have he : f (g • x) = f x := by simp only [f,Function.comp_apply,a.compat,a.inv]
      exact ⟨⟨show i (g • x) ∈ U by rw [a.compat]; exact stable _ hx.1,
        show f (g • x) ∈ O by rw [he];exact hx.2⟩,he⟩
  refine ⟨⟨A,⟨hy,fy⟩,⟨hA,?_,?_,?_⟩,orbit,W,O,hO,im,?_⟩,rfl,inter_subset_left⟩
  · change Convex ℝ (f '' A)
    rw [im]
    exact (convex_ball _ _).inter (convex_slice b W)
  · intro B hB op x hx
    have hh := hB hx
    obtain ⟨mem,eq,co⟩ := hv hh.2 (bound _ hh.1)
    obtain ⟨g,hg⟩ := fiber _ mem _ hh.1 eq
    let j := fun v => a.pr (g • s v)
    have he : j (f x) = x := by unfold j;rw [hg,a.left x]
    have cj : ContinuousAt j (f x) := a.hp.continuousAt.comp (continuousAt_const.smul co)
    have hn := cj (op.mem_nhds (show j (f x) ∈ B by rwa [he]))
    change f '' B ∈ 𝓝[f '' A] (f x)
    rw [im]
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨_,hn,?_⟩
    rintro v ⟨hvb,hvo,hbl,hw⟩
    obtain ⟨_,ev,_⟩ := hv hvo hw
    refine ⟨j v,hvb,?_⟩
    unfold f j
    rw [Function.comp_apply,a.right _ (by rw [a.inv,ev,hbl]),a.inv,ev]
  · intro v
    change IsPreconnected (A ∩ f ⁻¹' {v})
    rcases (A ∩ f ⁻¹' {v}).eq_empty_or_nonempty with h|⟨x,hx,e⟩
    · rw [h]; exact isPreconnected_empty
    rw [← show f x = v from e,orbit x hx]
    exact isPreconnected_range (continuous_id.smul continuous_const)
  · intro n hn
    obtain ⟨pr,eq,ww⟩ := label n hn
    obtain ⟨z,hz,ne,hb,hw⟩ := tangent b (ivec n) (f y) (hO.mem_nhds fy)
    have h0 : z (ivec n) = 0 := hw.trans eq
    have hz' : z ∈ f '' A := by
      rw [im]
      refine ⟨hz,hb.trans (a.unit y),?_⟩
      rw [ww]
      simpa [positive] using h0.ge
    obtain ⟨u,hu,rfl⟩ := hz'
    exact ⟨pr,eq,u,hu,ne,h0⟩
end Geo
#print axioms Geo.neighborhood
