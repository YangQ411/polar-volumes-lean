import Geo.GlobalModel
import Geo.RankSplit
import Mathlib.Analysis.Convex.Extreme

/-! The three types of actual centered charts determine the strata.
No choice of a globally fixed auxiliary complement is needed. -/
open Set P2B P3A Filter Topology Module
noncomputable section
namespace Geo

def OrbitLabels (H : Subgroup T) (F : Finset (Z 3)) : Prop :=
  (F = ∅ ∧ H = ⊥) ∨
  (∃ (S : Submodule ℝ (E 3)) (B : SideSplit H S), F = {B.U (1,0)}) ∨
  (∃ (S : Submodule ℝ (E 3)) (B : Splitting H S),
    F = {B.U (0,coordZ 0), B.U (0,coordZ 1)})

variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
  {M : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)} {x : Y}

def LabeledGerms (M : Y → P6.Dual) (b : E 3) : Prop :=
  ∀ x, ∃ g : Germ M b x, OrbitLabels (MulAction.stabilizer T x) g.W

def actives (W : Finset (Z 3)) (v : P6.Dual) : Finset (Z 3) :=
  W.filter (fun n => v (ivec n) = 0)

@[simp] theorem mem_actives {v : P6.Dual} {n : Z 3} :
    n ∈ actives W v ↔ n ∈ W ∧ v (ivec n) = 0 := Finset.mem_filter

theorem axes_ne (A : (ℤ × Z 2) ≃ₗ[ℤ] Z 3) :
    A (0,coordZ 0) ≠ A (0,coordZ 1) := by
  intro h
  have he := congrArg (fun p : ℤ × Z 2 => p.2 0) (A.injective h)
  simp [coordZ] at he

theorem OrbitLabels.direction {H : Subgroup T} (a : OrbitLabels H W) :
    ∃ d : P6.Dual, ∀ n ∈ W, 0 < d (ivec n) := by
  rcases a with ⟨rfl,_⟩ | ⟨S,B,rfl⟩ | ⟨S,B,rfl⟩
  · exact ⟨0,by simp⟩
  · let f : (ℝ × E 2) →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _
    refine ⟨(f.comp B.A.symm.toLinearMap).toContinuousLinearMap,?_⟩
    intro n hn
    obtain rfl := Finset.mem_singleton.mp hn
    change 0 < (B.A.symm (ivec (B.U (1,0)))).1
    rw [← B.lattice_eq,B.A.symm_apply_apply]
    norm_num
  · let f : (ℝ × E 2) →ₗ[ℝ] ℝ :=
      { toFun := fun p => p.2 0 + p.2 1
        map_add' := by intro x y; simp only [Prod.snd_add,Pi.add_apply]; ring
        map_smul' := by intro a x; simp [mul_add] }
    let d : P6.Dual := (f.comp B.A.symm.toLinearMap).toContinuousLinearMap
    have pos (i : Fin 2) : 0 < d (ivec (B.U (0,coordZ i))) := by
      change 0 < f (B.A.symm (ivec (B.U (0,coordZ i))))
      rw [← B.lattice_eq,B.A.symm_apply_apply]
      change 0 < ivec (coordZ i) 0 + ivec (coordZ i) 1
      fin_cases i <;> simp [ivec,coordZ]
    refine ⟨d,?_⟩
    intro n hn
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact pos 0
    · exact pos 1

theorem Germ.strictChart (g : Germ M b x)
    (a : OrbitLabels (MulAction.stabilizer T x) g.W) : StrictChart M b := by
  obtain ⟨d,hd⟩ := a.direction
  have hx := mem_image_of_mem M g.mem
  rw [g.region] at hx
  let f (t : ℝ) := (1-2*t*d b) • M x + t • d
  have hc : Continuous f := by unfold f; fun_prop
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ g.O := by
    apply mem_nhdsWithin_of_mem_nhds
    exact hc.continuousAt (g.opened.mem_nhds (by simpa [f] using hx.1 : f 0 ∈ g.O))
  obtain ⟨t,ht,ht'⟩ := (hh.and self_mem_nhdsWithin).exists
  have form (u : E 3) : f t u = (1-2*t*d b)*M x u + t*d u := rfl
  have hs : f t ∈ strict g.W := by
    intro n hn
    rw [form, (g.active n hn).2.1, mul_zero, zero_add]
    exact mul_pos (show 0 < t from ht') (hd n hn)
  refine ⟨x,g,f t,?_,hs⟩
  rw [g.region]
  refine ⟨ht,?_,fun n hn => (hs n hn).le⟩
  rw [form,hx.2.1]
  ring

theorem Polyhedral.orbitLabels (p : Polyhedral M b W) (a : LabeledGerms M b) (x : Y) :
    OrbitLabels (MulAction.stabilizer T x) (actives W (M x)) := by
  obtain ⟨g,hg⟩ := a x
  have eq : g.W = actives W (M x) := Finset.ext (fun n => (p.active x g n).trans mem_actives.symm)
  exact eq ▸ hg

theorem labeledGlobal [T2Space Y] [ContinuousSMul T Y] [CompactSpace Y] [ConnectedSpace Y]
    (hc : Continuous M) (level : ∀ y, M y b = 1/2) (chart : LabeledGerms M b) :
    ∃ W, Polyhedral M b W ∧
      ∀ x, OrbitLabels (MulAction.stabilizer T x) (actives W (M x)) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  obtain ⟨g,a⟩ := chart x
  obtain ⟨W,p⟩ := globalModel hc level (fun y => ⟨(chart y).choose⟩)
    (g.strictChart a)
  exact ⟨W,p,p.orbitLabels chart⟩

#check labeledGlobal
#print axioms labeledGlobal
end Geo
