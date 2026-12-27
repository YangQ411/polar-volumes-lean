import Results.FanExtreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.GroupTheory.Perm.Fin

open PolarVolumes.Area Set Matrix Equiv Equiv.Perm
noncomputable section
namespace RoundTwo.Polygon

variable {ι : Type} [Fintype ι] {p : ι → Plane}
def Exposed (p : ι → Plane) := ∀ i, ∃ y : Plane, ∀ j, j ≠ i → 0 < dot (p j - p i) y

theorem exposed (hi : Function.Injective p)
    (he : ∀ i, p i ∈ (convexHull ℝ (range p)).extremePoints ℝ) : Exposed p := by
  intro i
  have hm := ((convex_convexHull ℝ (range p)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp
    (he i)).2
  have hn : p i ∉ convexHull ℝ (range p \ {p i}) :=
    fun h => hm (convexHull_mono (sdiff_subset_sdiff (subset_convexHull ℝ _) (Subset.refl _)) h)
  obtain ⟨f,t,ht,htz⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (((finite_range p).sdiff).isClosed_convexHull ℝ) hn
  let y : Plane := ![f ![1,0], f ![0,1]]
  have repr (v : Plane) : f v = dot v y := by
    have hw : v = v 0 • (![1,0] : Plane) + v 1 • (![0,1] : Plane) := by
      apply plane_ext <;> simp
    calc
      _ = f (v 0 • (![1,0] : Plane) + v 1 • (![0,1] : Plane)) := congrArg f hw
      _ = _ := by rw [map_add,map_smul,map_smul]; rfl
  refine ⟨-y, fun j hj => ?_⟩
  have h := (ht _ (subset_convexHull ℝ _ (show p j ∈ range p \ {p i} from
    ⟨mem_range_self j, hi.ne hj⟩))).trans htz
  rw [repr,repr] at h
  simp only [dot, Pi.sub_apply, Pi.neg_apply] at *
  linarith

def turn (p : ι → Plane) (i j k : ι) := wedge (p j - p i) (p k - p i)

section
omit [Fintype ι]
lemma flip (i j k : ι) : turn p i j k = -turn p i k j := by
  unfold turn wedge
  ring

lemma rotate (i j k : ι) : turn p i j k = turn p j k i := by
  simp only [turn,wedge,Pi.sub_apply]
  ring

lemma smaller (h : Exposed p) {i j k : ι} (hj : j ≠ i) (hjk : k ≠ j)
    {y : Plane} (ha : 0 < dot (p j - p i) y)
    (hb : dot (p j - p i) y ≤ dot (p k - p i) y) : turn p i j k ≠ 0 := by
  obtain ⟨z,hz⟩ := h j
  have hc := hz i hj.symm
  have hd := hz k hjk
  intro he
  have hid : dot (p j-p i) y * dot (p k-p j) z =
      (dot (p j-p i) y - dot (p k-p i) y) * dot (p i-p j) z := by
    simp only [turn,wedge,dot,Pi.sub_apply] at *
    linear_combination (y 0*z 1-y 1*z 0)*he
  exact (mul_pos ha hd).not_ge (hid.trans_le (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hb) hc.le))

theorem no_three (h : Exposed p) {i j k : ι} (hj : j ≠ i) (hk : k ≠ i)
    (hjk : k ≠ j) : turn p i j k ≠ 0 := by
  obtain ⟨y,hy⟩ := h i
  rcases le_total (dot (p j-p i) y) (dot (p k-p i) y) with h1|h1
  · exact smaller h hj hjk (hy j hj) h1
  rw [flip]
  exact neg_ne_zero.mpr (smaller h hk hjk.symm (hy k hk) h1)

end
def Edge (p : ι → Plane) (i j : ι) := j ≠ i ∧ ∀ k, k ≠ i → k ≠ j → 0 < turn p i j k

theorem outgoing (h : Exposed p) (hn : 3 ≤ Fintype.card ι) (i : ι) : ∃ j, Edge p i j := by
  classical
  obtain ⟨y,hy⟩ := h i
  let s := Finset.univ.erase i
  have mem (k : ι) : k ∈ s ↔ k ≠ i := by simp [s]
  obtain ⟨a,ha⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image
    (fun j => wedge y (p j - p i) / dot (p j - p i) y) ⟨a,(mem a).mpr ha⟩
  have hj' := (mem j).mp hj
  refine ⟨j,hj',fun k hk hkj => ?_⟩
  have hm := (div_le_div_iff₀ (hy j hj') (hy k hk)).mp (hmin k ((mem k).mpr hk))
  have hy0 : 0 < y 0 ^ 2 + y 1 ^ 2 := by
    have t := hy j hj'
    unfold dot at t
    by_cases h0 : y 0 = 0
    · have h1 : y 1 ≠ 0 := by intro hh; simp [hh,h0] at t
      positivity
    positivity
  apply lt_of_le_of_ne _ (no_three h hj' hk hkj).symm
  apply nonneg_of_mul_nonneg_right _ hy0
  simp only [turn,dot,wedge] at *
  linear_combination hm

theorem successor (h : Exposed p) (hn : 3 ≤ Fintype.card ι) :
    ∃ σ : Perm ι, ∀ i, Edge p i (σ i) := by
  choose f hf using outgoing h hn
  have hi : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hj := hf j
    rw [← hij] at hj
    have ha := (hf i).2 j (Ne.symm hne) hj.1.symm
    have hb := hj.2 i hne (hf i).1.symm
    rw [rotate,rotate,flip] at ha
    linarith
  exact ⟨Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩,hf⟩

def outward (v w : Plane) : Plane := ![w 1-v 1,v 0-w 0]

lemma delta (v w x : Plane) :
    dot v (outward v w) - dot x (outward v w) = wedge (w-v) (x-v) := by
  simp [dot,outward,wedge]
  ring

lemma third (hn : 3 ≤ Fintype.card ι) (i j : ι) : ∃ k, k ≠ i ∧ k ≠ j := by
  classical
  have hs : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
    omega
  obtain ⟨k,hk,hkj⟩ := Finset.exists_mem_ne hs j
  exact ⟨k,(Finset.mem_erase.mp hk).1,hkj⟩

lemma different {σ : Perm ι} (h : ∀ i, Edge p i (σ i))
    (hn : 3 ≤ Fintype.card ι) (i : ι) : σ i ≠ σ.symm i := by
  intro he
  obtain ⟨k,hki,hkj⟩ := third hn i (σ i)
  have t := h (σ.symm i)
  rw [σ.apply_symm_apply,← he] at t
  have ha := t.2 k hkj hki
  have hb := (h i).2 k hki hkj
  rw [rotate,flip] at hb
  linarith

def fan (hi : Function.Injective p) (σ : Perm ι) (h : ∀ i, Edge p i (σ i))
    (hn : 3 ≤ Fintype.card ι) : Fan ι where
  p := p
  u := fun i => outward (p i) (p (σ i))
  prev := σ.symm
  next := σ
  inj := hi
  ends := σ.apply_symm_apply
  rot := by intro i y; simp [wedge,outward,dot]; ring
  face := by intro i; simp [outward,dot]; ring
  support := by
    intro i j
    rw [← sub_nonneg,delta]
    by_cases a : j = i
    · simp [a,wedge]
    by_cases b : j = σ i
    · simp [b,wedge,mul_comm]
    exact ((h i).2 j a b).le
  pos := by
    intro i
    have t := h (σ.symm i)
    rw [σ.apply_symm_apply] at t ⊢
    have ht := t.2 (σ i) (different h hn i) (h i).1
    simp [outward,wedge,turn] at *
    linarith

/-- Restriction to any orbit still gives a fan whose supports contain all vertices. -/
theorem connected (hi : Function.Injective p) (σ : Perm ι) (h : ∀ i, Edge p i (σ i))
    (hn : 3 ≤ Fintype.card ι) (i j : ι) : σ.SameCycle i j := by
  classical
  have : Nonempty ι := ⟨i⟩
  let F := fan hi σ h hn
  let I := {k : ι // σ.SameCycle i k}
  let : Nonempty I := ⟨⟨i,SameCycle.rfl⟩⟩
  let : Fintype I := Fintype.ofFinite _
  let G : Fan I := {
    p := fun a => p a.val
    u := fun a => F.u a.val
    prev := fun a => ⟨σ.symm a.val, sameCycle_symm_apply_right.mpr a.property⟩
    next := fun a => ⟨σ a.val, sameCycle_apply_right.mpr a.property⟩
    inj := fun _ _ e => Subtype.ext (hi e)
    ends := fun a => Subtype.ext (σ.apply_symm_apply a.val)
    rot := fun a => F.rot a.val
    face := fun a => F.face a.val
    support := fun a b => F.support a.val b.val
    pos := fun a => F.pos a.val }
  have sub : G.body ⊆ F.body := convexHull_mono (by
    rintro x ⟨a,rfl⟩
    exact ⟨a.val,rfl⟩)
  have heq : F.body = G.body := by
    refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) sub
    rintro x ⟨k,rfl⟩
    exact (G.mem_body_iff _).mpr (fun a => sub_nonneg.mpr (F.support a.val k))
  have he : p j ∈ F.body.extremePoints ℝ := by
    rw [F.extreme]
    exact ⟨j,rfl⟩
  rw [heq,G.extreme] at he
  obtain ⟨a,ha⟩ := he
  exact hi (show p a.val = p j from ha) ▸ a.property

theorem ordered {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane}
    (hi : Function.Injective v) (h : Exposed v) :
    ∃ c : Perm (Fin n), ∀ i, Edge (v ∘ c) i (finRotate n i) := by
  have hc : 3 ≤ Fintype.card (Fin n) := by simpa
  obtain ⟨σ,hσ⟩ := successor h hc
  let i : Fin n := ⟨0,by omega⟩
  have hs : IsCycle σ := (isCycle_iff_sameCycle (hσ i).1).mpr
    (fun {j} => iff_of_true (connected hi σ hσ hc i j) (hσ j).1)
  have hu : σ.support = Finset.univ := by
    ext j
    simp [mem_support,(hσ j).1]
  have he : (finRotate n).cycleType = σ.cycleType := by
    rw [cycleType_finRotate_of_le (by omega),hs.cycleType,hu,Finset.card_univ,Fintype.card_fin]
  obtain ⟨c,hc'⟩ := isConj_iff.mp (isConj_of_cycleType_eq he)
  have conv (j : Fin n) : c (finRotate n j) = σ (c j) := by
    rw [← hc']
    simp
  refine ⟨c,fun j => ⟨fun e => (hσ (c j)).1 (by rw [← conv,e]),?_⟩⟩
  intro k hk hkj
  have u := hσ (c j)
  rw [← conv] at u
  exact u.2 _ (c.injective.ne hk) (c.injective.ne hkj)

def RationalPoint (p : Plane) := ∀ j, ∃ q : ℚ, (q : ℝ) = p j

/-- No ordered data in the input. The equivalence witnesses cardinality alone. -/
theorem realize {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    {n : ℕ} (hn : 3 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ)) :
    ∃ v : Fin n → Plane, ∃ hi : Function.Injective v, ∃ h : ∀ i, Edge v i (finRotate n i),
      (∀ i, RationalPoint (v i)) ∧
      (fan hi (finRotate n) h (by simpa)).body = convexHull ℝ s ∧
      range v = (convexHull ℝ s).extremePoints ℝ := by
  obtain ⟨e⟩ := count
  let v := fun i => (e i).val
  have hi : Function.Injective v := Subtype.val_injective.comp e.injective
  have hr : range v = (convexHull ℝ s).extremePoints ℝ := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    intro hx
    obtain ⟨i,hi'⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,by simp [v,hi']⟩
  have heq : convexHull ℝ (range v) = convexHull ℝ s := by
    have hc := closure_convexHull_extremePoints (hs.isCompact_convexHull ℝ) (convex_convexHull ℝ _)
    rw [← hr,((finite_range v).isClosed_convexHull ℝ).closure_eq] at hc
    exact hc
  obtain ⟨c,hc⟩ := ordered hn hi (exposed hi (by rw [heq,← hr]; exact mem_range_self))
  have hr' : range (v ∘ c) = range v := by
    rw [Set.range_comp,c.surjective.range_eq,Set.image_univ]
  refine ⟨v ∘ c,hi.comp c.injective,hc,fun i =>
    hq _ (extremePoints_convexHull_subset (e (c i)).property),?_,hr'.trans hr⟩
  change convexHull ℝ (range (v ∘ c)) = _
  rw [hr',heq]

end RoundTwo.Polygon
