import Geo.GlobalStrata

/-! Read a nonzero feasible covector back on the original cone and its
unit link, including its actual stabilizer. -/
open Set P2B P3A Filter Topology Module
noncomputable section
namespace Geo

variable {Y X : Type*} [TopologicalSpace Y] [MulAction T Y]
  [TopologicalSpace X] [MulAction T X]
  {M : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}
  {μ : X → P6.Dual} {r : X → ℝ} {pr : X → Y}

/-- Actual radial coordinates and homogeneity, independent of
all convexity, orbit and polyhedral statements. -/
structure Radial (M : Y → P6.Dual) (μ : X → P6.Dual) (r : X → ℝ) (pr : X → Y) : Prop where
  pos : ∀ x, 0 < r x
  sep : ∀ x y, r x = r y → pr x = pr y → x = y
  onto : ∀ s : ℝ, 0 < s → ∀ y, ∃ x, r x = s ∧ pr x = y
  fixed : ∀ g : T, ∀ x, r (g • x) = r x
  compat : ∀ g : T, ∀ x, pr (g • x) = g • pr x
  hom : ∀ x, μ x = r x ^ 2 • M (pr x)

def normalizeAt (b : E 3) (v : P6.Dual) := (2 * v b)⁻¹ • v

structure Reading (M : Y → P6.Dual) (μ : X → P6.Dual) (r : X → ℝ) (pr : X → Y)
    (b : E 3) (W : Finset (Z 3)) (v : P6.Dual) (x : X) : Prop where
  pos : 0 < v b
  value : μ x = v
  radius : r x = Real.sqrt (2 * v b)
  normalized : M (pr x) = normalizeAt b v
  coneFiber : μ ⁻¹' {v} = range (fun g : T => g • x)
  linkFiber : M ⁻¹' {normalizeAt b v} = range (fun g : T => g • pr x)
  active : actives W v = actives W (M (pr x))
  stabilizer : MulAction.stabilizer T x = MulAction.stabilizer T (pr x)
  groups : OrbitLabels (MulAction.stabilizer T x) (actives W v)
  interior : actives W v = ∅ ↔
    range M ∈ 𝓝[{w : P6.Dual | w b = 1/2}] (normalizeAt b v)
  side : ∀ n, actives W v = {n} → Primitive n ∧ ∀ g : T, g • x = x ↔ ∃ t, wind n t = g
  pair : ∀ n ∈ actives W v, ∀ m ∈ actives W v, n ≠ m →
    Primitive n ∧ Primitive m ∧ BasisPair n m ∧ WindPair (MulAction.stabilizer T x) n m

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem Radial.stabilizer (a : Radial M μ r pr) (x : X) :
    MulAction.stabilizer T x = MulAction.stabilizer T (pr x) := by
  ext g
  change g • x = x ↔ g • pr x = pr x
  rw [← a.compat]
  exact ⟨congrArg pr, a.sep _ _ (a.fixed _ _)⟩

variable [ContinuousSMul T X]

theorem readOrbit (p : Stratified M b W) (a : Radial M μ r pr) :
    μ ⁻¹' {0} = ∅ ∧
    ∀ v, positive W v → v ≠ 0 → ∃ x, Reading M μ r pr b W v x := by
  have lev (y : Y) : M y b = 1/2 := by
    have hy := mem_range_self (f := M) y
    rw [p.normalized] at hy
    exact hy.1
  obtain ⟨pos,_,fiber,_⟩ :=
    p.link.cone b lev μ r pr a.pos a.sep a.fixed a.compat a.hom
  constructor
  · apply eq_empty_of_forall_notMem
    intro x hx
    have hp := pos x
    rw [show μ x = 0 from hx] at hp
    exact lt_irrefl (0:ℝ) hp
  · intro v hv ne
    have hm : v ∈ hull (range M) := by rw [p.cone]; exact hv
    have hp := p.reeb _ hm ne
    have : Nonempty Y := by obtain ⟨_,_,_,⟨y,_⟩,_⟩ := hm; exact ⟨y⟩
    rw [hull_eq_insert μ r pr a.onto a.hom] at hm
    obtain ⟨x,rfl⟩ := (mem_insert_iff.mp hm).resolve_left ne
    have level : 2 * μ x b = r x ^ 2 := by
      rw [a.hom,smul_apply,smul_eq_mul,lev]
      ring
    have norm : M (pr x) = normalizeAt b (μ x) := by
      unfold normalizeAt
      rw [level,a.hom,inv_smul_smul₀ (pow_ne_zero 2 (a.pos x).ne')]
    have eq : actives W (μ x) = actives W (M (pr x)) := by
      rw [a.hom,active_scale (sq_pos_of_pos (a.pos x))]
    have groups : OrbitLabels (MulAction.stabilizer T x) (actives W (μ x)) := by
      rw [a.stabilizer,eq]
      exact p.groups _
    refine ⟨x,hp,rfl,by rw [level,Real.sqrt_sq (a.pos x).le],norm,
      fiber x,by rw [← norm,p.link.fiber],eq,a.stabilizer x,groups,?_,?_,?_⟩
    · rw [eq,← norm,p.free_iff (mem_range_self _)]
    · exact fun _ he => groups.one he
    · intro n hn m hm ne
      exact ⟨((p.labels _).mp (mem_actives.mp hn).1).1.1,
        ((p.labels _).mp (mem_actives.mp hm).1).1.1,(groups.two ne hn hm).2⟩

#check readOrbit
#print axioms readOrbit
end Geo
