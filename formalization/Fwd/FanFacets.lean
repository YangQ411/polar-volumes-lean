import Fwd.FanCone

/-! Facets are maximal proper nonempty faces of a convex cone, defined by
positive homogeneity, addition and the summand property. -/
noncomputable section
namespace Fwd
open Sharp RoundTwo.Gen PolarVolumes GoodCone Set
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 30000
abbrev Y := ℝ × Area.Plane
variable {m : ℕ} {s : Param m ℤ}

def row (s : Param m ℤ) (i : Index m) : Y →ₗ[ℝ] ℝ where
  toFun := form (ray s i)
  map_add' _ _ := by simp [form]; ring
  map_smul' _ _ := by simp [form]; ring

def wall (s : Param m ℤ) (i : Index m) :=
  {a ∈ dual (ray s) | row s i a = 0}

structure Proper (K A : Set Y) : Prop where
  zero : (0 : Y) ∈ A
  sum : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A
  scale : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ A, t • x ∈ A
  summand : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ A → x ∈ A
  sub : A ⊆ K
  strict : A ≠ K

def Facet (K A : Set Y) := Proper K A ∧ ∀ B, Proper K B → A ⊆ B → B ⊆ A

theorem dualPointed (s : Param m ℤ) (a : Y) (ha : a ∈ dual (ray s))
    (hb : -a ∈ dual (ray s)) : a = 0 := by
  apply separates s
  intro i
  have he : 0 ≤ row s i (-a) := hb i
  rw [map_neg, neg_nonneg] at he
  exact le_antisymm he (ha i)

theorem dualInterior (s : Param m ℤ) : ((1,0) : Y) ∈ interior (dual (ray s)) := by
  let U (i : Index m) := {x : Y | 0 < form (ray s i) x}
  have ho (i : Index m) : IsOpen (U i) := by
    apply isOpen_lt continuous_const
    unfold form
    fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset ((isOpen_iInter_of_finite ho).mem_nhds ?_) ?_
  · exact mem_iInter.mpr (fun i => by simp [U,form,ray])
  · exact fun a ha i => le_of_lt (mem_iInter.mp ha i)

theorem wallProper (s : Param m ℤ) (i : Index m) :
    Proper (dual (ray s)) (wall s i) where
  zero := ⟨fun j => le_of_eq (map_zero (row s j)).symm,map_zero _⟩
  sum x hx y hy := by
    refine ⟨fun j => ?_,by rw [map_add,hx.2,hy.2,add_zero]⟩
    change 0 ≤ row s j (x+y)
    rw [map_add]
    exact add_nonneg (hx.1 j) (hy.1 j)
  scale t ht x hx := by
    refine ⟨fun j => ?_,by rw [map_smul,hx.2,smul_zero]⟩
    change 0 ≤ row s j (t • x)
    rw [map_smul]
    exact mul_nonneg ht (hx.1 j)
  summand x hx y hy h := by
    have e : row s i (x+y) = 0 := h.2
    rw [map_add] at e
    have h₁ : 0 ≤ row s i x := hx i
    have h₂ : 0 ≤ row s i y := hy i
    exact ⟨hx,by linarith⟩
  sub _ h := h.1
  strict := by
    intro e
    have h : ((1,0) : Y) ∈ wall s i := e.symm ▸ interior_subset (dualInterior s)
    have h' : form (ray s i) ((1,0) : Y) = 0 := h.2
    simp [form,ray] at h'

theorem someWall {A : Set Y} (h : Proper (dual (ray s)) A) :
    ∃ i, A ⊆ wall s i := by
  by_contra! hn
  have pos (i : Index m) : ∃ x ∈ A, 0 < row s i x := by
    obtain ⟨x,hx,hne⟩ := Set.not_subset.mp (hn i)
    exact ⟨x,hx,lt_of_le_of_ne (h.sub hx i) (fun he => hne ⟨h.sub hx,he.symm⟩)⟩
  choose x hx px using pos
  have sums (t : Finset (Index m)) : ∑ i ∈ t, x i ∈ A := by
    induction t using Finset.induction_on with
    | empty => simpa using h.zero
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact h.sum _ (hx _) _ ih
  let y := ∑ i, x i
  have hy : y ∈ A := sums _
  have py (i : Index m) : 0 < row s i y := by
    unfold y
    rw [map_sum]
    exact Finset.sum_pos' (fun j _ => h.sub (hx j) i) ⟨i,Finset.mem_univ _,px i⟩
  apply h.strict
  refine Set.Subset.antisymm h.sub ?_
  intro a ha
  let t := fun i => row s i a / row s i y
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  have htk : 0 ≤ t k := div_nonneg (ha k) (py k).le
  have b : t k • y - a ∈ dual (ray s) := by
    intro i
    change 0 ≤ row s i (t k • y - a)
    rw [map_sub,map_smul,smul_eq_mul,sub_nonneg]
    exact (div_le_iff₀ (py i)).mp (hk i (Finset.mem_univ i))
  apply h.summand a ha _ b
  rw [show a + (t k • y - a) = t k • y by abel]
  exact h.scale _ htk _ hy

def innerEdge (s : Param m ℤ) (i : Index m) : Y :=
  let v := Toric.cross (ray s i) (ray s (σ m i))
  ((v.2.2:ℝ), ![(v.1:ℝ),(v.2.1:ℝ)])

theorem edgeRow (s : Param m ℤ) (i j : Index m) :
    row s j (innerEdge s i) =
      ((PentagonToric.det (ray s i) (ray s (σ m i)) (ray s j) : ℤ) : ℝ) := by
  rw [← Toric.ev_cross]
  simp [row,form,innerEdge,Toric.ev]
  ring

theorem edgePos (hs : Strict (point s)) (i j : Index m) :
    if j = i ∨ j = σ m i then row s j (innerEdge s i) = 0
    else 1 ≤ row s j (innerEdge s i) := by
  rw [edgeRow]
  have h := supports hs i j
  split at h
  · next he => rw [ite_eq_left he,h,Int.cast_zero]
  · next he =>
      rw [ite_eq_right he]
      have h' : (1 : ℤ) ≤ PentagonToric.det (ray s i) (ray s (σ m i)) (ray s j) := h
      exact_mod_cast h'

theorem singleActive (hs : Strict (point s)) (i : Index m) :
    ∃ a ∈ wall s i, ∀ j, j ≠ i → 1 ≤ row s j a := by
  let p := (σ m).symm i
  have hp : σ m p = i := (σ m).apply_symm_apply i
  have hpq : p ≠ σ m i := fun e => twoStep i ((congrArg (σ m) e.symm).trans hp)
  let a := innerEdge s p + innerEdge s i
  have ha (j : Index m) (hj : j ≠ i) : 1 ≤ row s j a := by
    unfold a
    rw [map_add]
    have l := edgePos hs p j
    have r := edgePos hs i j
    rw [hp] at l
    split at l
    · next h =>
        have h' : j ≠ σ m i := fun e => hpq ((h.resolve_right hj).symm.trans e)
        rw [ite_eq_right (not_or.mpr ⟨hj,h'⟩)] at r
        linarith
    · split at r <;> linarith
  have h₀ : row s i a = 0 := by
    unfold a
    have l := edgePos hs p i
    have r := edgePos hs i i
    rw [ite_eq_left (Or.inr hp.symm)] at l
    rw [ite_eq_left (Or.inl rfl)] at r
    rw [map_add,l,r,add_zero]
  refine ⟨a,⟨fun j => ?_,h₀⟩,ha⟩
  change 0 ≤ row s j a
  by_cases e : j = i
  · rw [e,h₀]
  · exact zero_le_one.trans (ha j e)

theorem irredundant (hs : Strict (point s)) (i : Index m) :
    ∃ a : Y, form (ray s i) a < 0 ∧ ∀ j, j ≠ i → 0 ≤ form (ray s j) a := by
  obtain ⟨x,hx,hp⟩ := singleActive hs i
  have e (j : Index m) : row s j (1,0) = 1 := by simp [row,form,ray]
  refine ⟨x - (1,0),?_,fun j hj => ?_⟩
  · change row s i (x - (1,0)) < 0
    rw [map_sub,hx.2,e]
    norm_num
  · change 0 ≤ row s j (x - (1,0))
    rw [map_sub,e]
    exact sub_nonneg.mpr (hp j hj)

theorem incomparable (hs : Strict (point s)) {i j : Index m}
    (h : wall s i ⊆ wall s j) : i = j := by
  obtain ⟨x,hx,hp⟩ := singleActive hs i
  by_contra ne
  have t := hp j (Ne.symm ne)
  rw [(h hx).2] at t
  exact one_ne_zero (le_antisymm t zero_le_one)

theorem allFacets (hs : Strict (point s)) (A : Set Y) :
    Facet (dual (ray s)) A ↔ ∃! i, A = wall s i := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := someWall h.1
    have e := Set.Subset.antisymm hi (h.2 _ (wallProper s i) hi)
    exact ⟨i,e,fun j ej => incomparable hs (by rw [← ej,← e])⟩
  · rintro ⟨i,rfl,_⟩
    refine ⟨wallProper s i,?_⟩
    intro B hb sub
    obtain ⟨j,hj⟩ := someWall hb
    rw [incomparable hs (sub.trans hj)]
    exact hj
#check row
#print axioms row
#check wall
#print axioms wall
#check Facet
#print axioms Facet
#check dualPointed
#print axioms dualPointed
#check dualInterior
#print axioms dualInterior
#check wallProper
#print axioms wallProper
#check someWall
#print axioms someWall
#check innerEdge
#print axioms innerEdge
#check edgeRow
#print axioms edgeRow
#check edgePos
#print axioms edgePos
#check singleActive
#print axioms singleActive
#check irredundant
#print axioms irredundant
#check incomparable
#print axioms incomparable
#check allFacets
#print axioms allFacets
end Fwd

