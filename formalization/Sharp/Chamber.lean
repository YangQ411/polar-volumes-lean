import Sharp.Fans
import Sharp.Shift
noncomputable section
namespace Sharp
open RoundTwo.Gen PolarVolumes.Area RoundTwo PolarVolumes.Incidence Set
variable {m : ℕ} {p : Index m → V ℤ}

theorem tight (h : Strict p) (i j : Index m) :
    (asFan h).slack j ((asFan h).p i) = 0 ↔ i = j ∨ i = σ m j := by
  let F := asFan h
  constructor
  · intro he
    by_contra! he'
    have hp := (edges h j).2 i he'.1 he'.2
    change dot (F.p j) (Polygon.outward (F.p j) (F.p (σ m j))) -
      dot (F.p i) (Polygon.outward (F.p j) (F.p (σ m j))) = 0 at he
    rw [Polygon.delta] at he
    exact hp.ne' he
  · rintro (rfl|rfl)
    · exact sub_self _
    · exact sub_eq_zero.mpr (F.face j).symm

theorem dual_identity (u v w x : V ℝ) (hu : 1 - paired u x = 0) (hv : 1 - paired v x = 0) :
    det (v-u) (w-u) = det u v * (1-paired w x) := by
  simp only [det,paired,Prod.fst_sub,Prod.snd_sub] at *
  linear_combination (v.1*w.2-v.2*w.1)*hu - (u.1*w.2-u.2*w.1)*hv

theorem dual_strict (h : Strict p) (ho : 0 ∈ interior (asFan h).body) :
    facets (asFan h) 0 ∈ strictRows (σ m) := by
  let F := asFan h
  have hpos := (F.interior_iff 0).mp ho
  have hd (i : Index m) : 0 < det (facets F 0 i) (facets F 0 (σ m i)) := by
    have he : F.prev (σ m i) = i := (σ m).symm_apply_apply _
    change 0 < wedge (F.normal i 0) (F.normal (σ m i) 0)
    have hh := F.normal_det 0 (σ m i)
    have hp := F.pos (σ m i)
    rw [he] at hh hp
    rw [hh]
    exact div_pos hp (mul_pos (hpos _) (hpos _))
  refine ⟨hd,?_⟩
  intro i j hji hjn
  let k := σ m i
  have eqn (l : Index m) := normalizedGap F 0 (F.p k) ho l
  have hu := eqn i
  have hv := eqn k
  have hw := eqn j
  rw [sub_zero,(tight h k i).mpr (.inr rfl),zero_div] at hu
  rw [sub_zero,(tight h k k).mpr (.inl rfl),zero_div] at hv
  rw [sub_zero] at hw
  have hs : 0 < F.slack j (F.p k) := by
    refine lt_of_le_of_ne (sub_nonneg.mpr (F.support j k)) ?_
    intro he
    rcases (tight h k j).mp he.symm with he|he
    · exact hjn he.symm
    · exact hji ((σ m).injective he).symm
  change 0 < det (facets F 0 k - facets F 0 i) (facets F 0 j - facets F 0 i)
  rw [dual_identity _ _ _ (xy (F.p k)) hu hv]
  exact mul_pos (hd i) (hw.symm ▸ div_pos hs (hpos j) : 0 < gap (facets F 0) j (xy (F.p k)))

theorem rows_eq {s : Param m ℤ} (h : Strict (moved s)) :
    facets (asFan h) 0 = RoundTwoPlus.rowCast m (row (asQ s)) := by
  funext i
  have hs : (asFan h).slack i 0 = ((height s i : ℤ) : ℝ) := by
    change dot (castV (moved s i)) (Polygon.outward (castV (moved s i))
      (castV (moved s (σ m i)))) - dot 0 _ = _
    simp [dot,castV,Polygon.outward,height,det]
    ring
  simp only [facets,xy,Fan.normal,hs,RoundTwoPlus.rowCast,row,asQ,← Frame.map_moved,
    ← Frame.map_height]
  have he : (asFan h).u i = Polygon.outward (castV (moved s i)) (castV (moved s (σ m i))) := rfl
  rw [he]
  ext <;> simp [Polygon.outward,castV,div_eq_mul_inv] <;> ring

theorem realize {s : Param m ℤ} (h : Strict (moved s)) (hh : ∀ i, 0 < height s i) :
    RoundTwoPlus.Realizes m (row (asQ s)) (asFan h) := by
  have ho : 0 ∈ interior (asFan h).body := zero_inside h hh
  have hq := dual_strict h ho
  rw [rows_eq h] at hq
  exact ⟨hq,rfl,ho,rows_eq h,(asFan h).extreme.symm,edges h,tight h,
    RoundTwoPlus.rationalVertices _ _ _ hq ho (rows_eq h) (tight h)⟩

def Increasing (s : Param m ℤ) : Prop :=
  ∀ i j : Index m, 1 ≤ i.val → i.val < j.val → xx s i < xx s j

theorem chainHull (m a : ℕ) (ha : 1 ≤ a) (b : Param m ℤ) :
    ∃ s : Param m ℤ, Class a b s ∧ prodX s ≠ 0 ∧ Increasing s ∧ Strict (point s) ∧
      Admissible (point s) ∧ UnitCorner (point s) ∧
      Nonempty (Index m ≃ (hull (point s)).extremePoints ℝ) := by
  obtain ⟨s,hc,hD,hs,hx⟩ := Chain.construct m a ha b
  obtain ⟨hp,hu⟩ := model hs
  refine ⟨s,hc,hD,hx,hs,hp,hu,?_⟩
  rw [← hp.extreme]
  exact ⟨Equiv.ofInjective _ hp.inj⟩

structure Chamber (s : Param m ℤ) : Prop where
  inc : Increasing s
  product : prodX s ≠ 0
  strict : Strict (point s)
  positive : 0 < det (get s (iO m)) (get s (iX m))
  turns : Strict (moved s)
  heights : ∀ j, 0 < height s j
  regular : Regular (asQ s)
  vertices : Frame.verticesOf (row (asQ s)) = moved (asQ s)
  realFan : RoundTwoPlus.Realizes m (row (asQ s)) (asFan turns)
  body : Cov.act (mat s) (vec s) '' hull (point s) = (asFan turns).body

theorem chamber (m a : ℕ) (ha : 1 ≤ a) (b : Param m ℤ) :
    ∃ s : Param m ℤ, Class a b s ∧ Chamber s := by
  obtain ⟨s,hc,hD,hx,hs,_⟩ := chainHull m a ha b
  obtain ⟨L,hdet,hh⟩ := ((Shift.along_det a ha s).and (Shift.along_height a ha s hs)).exists
  let t := Shift.along s (a*L)
  have ht : Strict (point t) := by unfold t; rwa [Shift.along_point]
  have hdt : prodX t ≠ 0 := by unfold t; rwa [Shift.along_prod]
  have hm := Shift.moved_strict t ht hdet
  have hr : Regular (asQ t) := Frame.regular_map (Int.castRingHom ℚ) (by exact Int.cast_injective)
    ⟨hdt,hdet.ne',fun i => (hh i).ne',fun i => (hm i _ (twoStep i) (Cyclic.rotate_ne m _)).ne'⟩
  have hq := Frame.regular_lines hr
  refine ⟨t,fun i => (Shift.along_class a s L i).trans (hc i),?_,hdt,ht,hdet,hm,hh,hr,
    Frame.vertices_rows _ hq.1 hq.2,realize hm hh,image_eq t⟩
  intro i j hi hij
  unfold t
  rw [Shift.along_x,Shift.along_x]
  exact hx i j hi hij

#print axioms chainHull
#print axioms chamber
end Sharp
