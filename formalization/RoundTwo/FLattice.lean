import RoundTwo.FCBase
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! # Height-one rays and the ambient integral lattices -/
noncomputable section
open Set MeasureTheory PolarVolumes.Area
namespace RoundTwo.FL
open FC

abbrev Lattice := (Fin 2 → ℤ) × ℤ

def embed (n : Lattice) : Moment := (fun i => n.1 i, n.2)

def lift (p : Plane) : Moment := (p,1)

def pair (v y : Moment) : ℝ := dot v.1 y.1 + v.2 * y.2

theorem pair_direction (c : ℝ) (x : Plane) (y : Moment) :
    pair (c • lift x) y = c * height x y := by
  simp [pair, lift, height, dot]
  ring

theorem integral_lifts {s : Set Plane} (hl : ∀ x ∈ s, ∀ i, ∃ a : ℤ, (a : ℝ) = x i)
    {x : Plane} (hx : x ∈ (convexHull ℝ s).extremePoints ℝ) :
    ∃ n : Lattice, n.2 = 1 ∧ embed n = lift x := by
  choose a ha using hl x (extremePoints_convexHull_subset hx)
  exact ⟨(a,1),rfl,Prod.ext (funext ha) (by simp [embed,lift])⟩

/-- The integral dual is tested against the full ambient lattice. -/
theorem dual_lattice (y : Moment) :
    (∀ n : Lattice, ∃ a : ℤ, (a : ℝ) = pair (embed n) y) ↔ y ∈ range embed := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h (![1,0],0)
    obtain ⟨b,hb⟩ := h (![0,1],0)
    obtain ⟨c,hc⟩ := h (0,1)
    simp [pair, embed, dot] at ha hb hc
    exact ⟨(![a,b],c),Prod.ext (plane_ext ha hb) hc⟩
  · rintro ⟨m,rfl⟩ n
    refine ⟨n.1 0 * m.1 0 + n.1 1 * m.1 1 + n.2 * m.2, ?_⟩
    simp [pair, embed, dot]

def cell : Set Moment :=
  (Set.pi univ fun _ => Ico (0:ℝ) 1) ×ˢ Ico 0 1

theorem cell_measurable : MeasurableSet cell :=
  (MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ico)).prod measurableSet_Ico

theorem covolume : volume cell = 1 := by
  unfold cell
  rw [Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_pi_Ico (a := fun _ : Fin 2 => 0) (b := fun _ => 1), Real.volume_Ico]
  simp

theorem fractional (x : ℝ) (k : ℤ) : x - k ∈ Ico (0:ℝ) 1 ↔ ⌊x⌋ = k := by
  rw [mem_Ico, Int.floor_eq_iff]
  constructor <;> intro h <;> constructor <;> linarith

theorem fundamental (y : Moment) : ∃! m : Lattice, y - embed m ∈ cell := by
  refine ⟨(fun i => ⌊y.1 i⌋,⌊y.2⌋), ⟨fun i _ => (fractional _ _).mpr rfl,
    (fractional _ _).mpr rfl⟩, ?_⟩
  intro m hm
  exact Prod.ext (funext fun i => ((fractional (y.1 i) (m.1 i)).mp
    (hm.1 i (mem_univ _))).symm) ((fractional y.2 m.2).mp hm.2).symm

/-- All finite nonnegative linear combinations of height-one lifts. -/
def primal (s : Set Plane) := PointedCone.hull ℝ (lift '' s)

theorem direction_mem {s : Set Plane} {x : Plane} (hx : x ∈ convexHull ℝ s) :
    lift x ∈ primal s := by
  have h : Convex ℝ {p | lift p ∈ primal s} := by
    intro p hp q hq a b ha hb hab
    have e : lift (a • p + b • q) = a • lift p + b • lift q := by
      exact Prod.ext rfl (by simp [lift,hab])
    exact show lift (a • p + b • q) ∈ primal s from e.symm ▸
      (primal s).add_mem (PointedCone.smul_mem _ ha hp) (PointedCone.smul_mem _ hb hq)
  apply convexHull_min (t := {p | lift p ∈ primal s}) _ h hx
  exact fun p hp => PointedCone.subset_hull (mem_image_of_mem _ hp)

theorem primal_iff (s : Set Plane) (v : Moment) :
    v ∈ primal s ↔ v = 0 ∨ ∃ p ∈ convexHull ℝ s, ∃ c : ℝ, 0 < c ∧ v = c • lift p := by
  constructor
  · intro hv
    unfold primal PointedCone.hull at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨p,hp,rfl⟩ := hv
      exact Or.inr ⟨p,subset_convexHull ℝ s hp,1,one_pos,(one_smul _ _).symm⟩
    | zero => exact Or.inl rfl
    | add v w _ _ iv iw =>
      rcases iv with rfl | ⟨p,hp,a,ha,rfl⟩
      · rwa [zero_add]
      rcases iw with rfl | ⟨q,hq,b,hb,rfl⟩
      · rw [add_zero]
        exact Or.inr ⟨p,hp,a,ha,rfl⟩
      have hc := add_pos ha hb
      refine Or.inr ⟨_,convex_convexHull ℝ s hp hq
        (div_nonneg ha.le hc.le) (div_nonneg hb.le hc.le)
        (by rw [← add_div, div_self hc.ne']),a+b,hc,?_⟩
      refine Prod.ext ?_ (by simp [lift])
      simp only [Prod.fst_add, Prod.smul_fst, lift, smul_add, smul_smul]
      rw [mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne']
    | smul t v _ iv =>
      change (t.val : ℝ) • v = 0 ∨ ∃ p ∈ convexHull ℝ s, ∃ c : ℝ, 0 < c ∧
        t.val • v = c • lift p
      rcases iv with rfl | ⟨p,hp,a,ha,rfl⟩
      · exact Or.inl (smul_zero _)
      rcases t.property.eq_or_lt with ht | ht
      · exact Or.inl (by rw [← ht, zero_smul])
      exact Or.inr ⟨p,hp,t.val*a,mul_pos ht ha,smul_smul _ _ _⟩
  · rintro (rfl | ⟨p,hp,c,hc,rfl⟩)
    · exact (primal s).zero_mem
    exact PointedCone.smul_mem _ hc.le (direction_mem hp)

theorem section_one (s : Set Plane) (x : Plane) :
    lift x ∈ primal s ↔ x ∈ convexHull ℝ s := by
  refine ⟨fun h => ?_, direction_mem⟩
  rcases (primal_iff _ _).mp h with he | ⟨p,hp,c,_,he⟩
  · simpa [lift] using congrArg Prod.snd he
  have hc : 1 = c := by simpa [lift] using congrArg Prod.snd he
  rw [← hc,one_smul] at he
  exact (show x = p from congrArg Prod.fst he).symm ▸ hp

theorem dual_cone (s : Set Plane) :
    {y | ∀ v ∈ primal s, 0 ≤ pair v y} = cone (convexHull ℝ s) := by
  ext y
  constructor
  · intro h p hp
    simpa [pair,lift,height] using h _ (direction_mem hp)
  · intro h v hv
    rcases (primal_iff _ _).mp hv with rfl | ⟨p,hp,c,hc,rfl⟩
    · simp [pair,dot]
    rw [pair_direction]
    exact mul_nonneg hc.le (h p hp)

theorem dual_extreme {s : Set Plane} (hs : s.Finite) :
    {y | ∀ v ∈ primal s, 0 ≤ pair v y} = cone ((convexHull ℝ s).extremePoints ℝ) :=
  (dual_cone s).trans (cone_extreme hs)

theorem primal_extreme {s : Set Plane} (hs : s.Finite) :
    primal s = primal ((convexHull ℝ s).extremePoints ℝ) := by
  have hf : ((convexHull ℝ s).extremePoints ℝ).Finite := hs.subset extremePoints_convexHull_subset
  have he := closure_convexHull_extremePoints (hs.isCompact_convexHull ℝ) (convex_convexHull ℝ _)
  rw [(hf.isClosed_convexHull ℝ).closure_eq] at he
  exact SetLike.ext fun v => by rw [primal_iff,primal_iff,he]

theorem reeb_interior (s : Set Plane) (x : Plane) {c : ℝ} (hc : 0 < c) :
    c • lift x ∈ interior (primal s : Set Moment) ↔ x ∈ interior (convexHull ℝ s) := by
  constructor
  · intro h
    have hf : Continuous fun p => c • lift p := by unfold lift; fun_prop
    have hs : (fun p => c • lift p) ⁻¹' (primal s : Set Moment) ⊆ convexHull ℝ s :=
      fun p hp => (section_one s p).mp ((PointedCone.smul_mem_iff _ hc).mp hp)
    exact interior_mono hs (preimage_interior_subset_interior_preimage hf h)
  intro hx
  let D := {v : Moment | 0 < v.2}
  let f := fun v : Moment => v.2⁻¹ • v.1
  have hd : IsOpen D := isOpen_lt continuous_const continuous_snd
  have hf : ContinuousOn f D :=
    (continuous_snd.continuousOn.inv₀ fun _ hv => ne_of_gt hv).smul continuous_fst.continuousOn
  have hs : D ∩ f ⁻¹' interior (convexHull ℝ s) ⊆ (primal s : Set Moment) := by
    intro v hv
    have h : 0 < v.2 := hv.1
    refine (primal_iff _ _).mpr (Or.inr ⟨f v,interior_subset hv.2,v.2,h,?_⟩)
    exact Prod.ext (smul_inv_smul₀ h.ne' v.1).symm (by simp [lift])
  apply interior_maximal hs (hf.isOpen_inter_preimage hd isOpen_interior)
  exact ⟨by simpa [D,lift] using hc,by simpa [f,lift,inv_smul_smul₀ hc.ne'] using hx⟩

end RoundTwo.FL
