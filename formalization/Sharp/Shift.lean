import Sharp.Chain
import Sharp.Domain
/-! The six integral frame parameters move to an interior-origin chart without
changing any chain parameter. Every leading height coefficient is a sum of tests. -/
namespace Sharp
open RoundTwo.Gen Filter
namespace Shift
variable {m : ℕ}

def dir (j : Label m) : ℤ :=
  if j.1.val = 0 then -1 else if j.1.val = 1 then (if j.2 then 0 else 3)
  else if j.1.val = 2 then (if j.2 then 3 else 0) else 0

def along (s : Param m ℤ) (t : ℤ) : Param m ℤ :=
  fun j => s j + t * dir j

theorem along_class (a : ℕ) (s : Param m ℤ) (L : ℤ) : Class a s (along s (a*L)) := by
  intro i
  exact Int.ModEq.symm (Int.modEq_iff_add_fac.mpr ⟨L*dir i,by rw [along,mul_assoc]⟩)

theorem along_x (s : Param m ℤ) (t : ℤ) (i : Index m) :
    xx (along s t) i = xx s i := by
  unfold xx
  split
  · rfl
  · split
    · rfl
    · have h0 : i.val ≠ 0 := by omega
      have h1 : i.val ≠ 1 := by omega
      simp [along,dir,h0,h1,show i.val ≠ 2 by omega]

theorem along_u (s : Param m ℤ) (t : ℤ) (i : Index m) :
    uu (along s t) i = uu s i := by
  unfold uu
  split
  · rfl
  · simp [along,dir,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega,show i.val ≠ 2 by omega]

theorem along_prod (s : Param m ℤ) (t : ℤ) :
    prodX (along s t) = prodX s := by simp only [prodX,dx,along_x]

theorem along_point (s : Param m ℤ) (t : ℤ) :
    point (along s t) = point s := by
  funext i
  simp only [point,along_x,along_prod,along_u]

def addDir (v w : V ℤ) (t : ℤ) : V ℤ := (v.1+t*w.1,v.2+t*w.2)
def base (v : V ℤ) : V ℤ := (3*v.1-1,3*v.2-1)

theorem along_moved (s : Param m ℤ) (t : ℤ) (i : Index m) :
    moved (along s t) i = addDir (moved s i) (base (point s i)) t := by
  unfold moved
  rw [along_point]
  ext <;> simp [act,get,iC,iO,iX,along,dir,addDir,base] <;> ring

theorem eventual_det {u v : V ℤ} (h : 0 < det u v) (w z : V ℤ) (a : ℕ) (ha : 1 ≤ a) :
    ∀ᶠ L : ℤ in atTop, 0 < det (addDir w u (a*L)) (addDir z v (a*L)) := by
  let c := (a:ℤ)^2 * det u v
  let b := (a:ℤ) * (det u z + det w v)
  have h₁ : 0 < c := mul_pos (sq_pos_of_pos (by omega)) h
  filter_upwards [eventually_gt_atTop (0:ℤ),eventually_gt_atTop (-b),
    eventually_gt_atTop (-det w z)] with L hp hb hd
  have hx := mul_le_mul_of_nonneg_right (show 1 ≤ c by omega) hp.le
  have hy := mul_le_mul_of_nonneg_right (show 1 ≤ c*L + b by linarith only [hx,hb]) hp.le
  rw [show det (addDir w u (a*L)) (addDir z v (a*L)) =
      (c*L+b)*L + det w z by simp only [addDir,c,b,det]; ring]
  linarith only [hy,hd]

theorem turn_nonneg {p : Index m → V ℤ} (hp : Strict p) (i j : Index m) :
    0 ≤ turn p i (σ m i) j := by
  by_cases h : j = i
  · simp [turn,h,det]
  by_cases g : j = σ m i
  · simp [turn,g,det,mul_comm]
  exact (hp i j h g).le

theorem base_det (s : Param m ℤ) (hs : Strict (point s)) (i : Index m) :
    0 < det (base (point s i)) (base (point s (σ m i))) := by
  have hk : (iC m ≠ i ∧ iC m ≠ σ m i) ∨ (iO m ≠ i ∧ iO m ≠ σ m i) ∨
      (iX m ≠ i ∧ iX m ≠ σ m i) := by
    have hc : (iC m).val = 0 := rfl
    have ho : (iO m).val = 1 := rfl
    have hx : (iX m).val = 2 := rfl
    by_cases h0 : (iC m).val ≠ i.val ∧ (iC m).val ≠ (σ m i).val
    · exact Or.inl ⟨fun h => h0.1 (congrArg Fin.val h), fun h => h0.2 (congrArg Fin.val h)⟩
    by_cases h1 : (iO m).val ≠ i.val ∧ (iO m).val ≠ (σ m i).val
    · exact Or.inr (Or.inl ⟨fun h => h1.1 (congrArg Fin.val h), fun h => h1.2 (congrArg Fin.val h)⟩)
    have h2 : (iX m).val ≠ i.val ∧ (iX m).val ≠ (σ m i).val := by omega
    exact Or.inr (Or.inr ⟨fun h => h2.1 (congrArg Fin.val h), fun h => h2.2 (congrArg Fin.val h)⟩)
  have ht : det (base (point s i)) (base (point s (σ m i))) =
      3 * (turn (point s) i (σ m i) (iC m) + turn (point s) i (σ m i) (iO m) +
        turn (point s) i (σ m i) (iX m)) := by
    simp only [turn, (anchors s).1, (anchors s).2.1, (anchors s).2.2, base, det,
      Prod.fst_sub,Prod.snd_sub]
    ring
  rw [ht]
  have hc := turn_nonneg hs i (iC m)
  have ho := turn_nonneg hs i (iO m)
  have hx := turn_nonneg hs i (iX m)
  rcases hk with h|h|h <;> have := hs i _ h.1 h.2 <;> omega

theorem along_det (a : ℕ) (ha : 1 ≤ a) (s : Param m ℤ) :
    ∀ᶠ L : ℤ in atTop, 0 < det (get (along s (a*L)) (iO m)) (get (along s (a*L)) (iX m)) := by
  have h := eventual_det (u:=(3,0)) (v:=(0,3)) (by norm_num [det])
    (get s (iO m)) (get s (iX m)) a ha
  simpa [get,addDir,iO,iX,along,dir] using h

theorem along_height (a : ℕ) (ha : 1 ≤ a) (s : Param m ℤ) (hs : Strict (point s)) :
    ∀ᶠ L : ℤ in atTop, ∀ i : Index m, 0 < height (along s (a*L)) i := by
  refine eventually_all.2 fun i => ?_
  simp only [height,along_moved]
  exact eventual_det (base_det s hs i) (moved s i) (moved s (σ m i)) a ha

theorem moved_strict (s : Param m ℤ) (hs : Strict (point s))
    (hd : 0 < det (get s (iO m)) (get s (iX m))) : Strict (moved s) := by
  intro i j hji hjn
  rw [show turn (moved s) i (σ m i) j = det (get s (iO m)) (get s (iX m)) *
    turn (point s) i (σ m i) j by
      simp only [turn,det,Prod.fst_sub,Prod.snd_sub,moved,act]
      ring]
  exact mul_pos hd (hs i j hji hjn)
end Shift

theorem shift (m : ℕ) (a : ℕ) (ha : 1 ≤ a) (b : Param m ℤ) :
    ∃ s : Param m ℤ, Class a b s ∧ prodX s ≠ 0 ∧ Strict (point s) ∧
      0 < det (get s (iO m)) (get s (iX m)) ∧ Strict (moved s) ∧
      ∀ j, 0 < height s j := by
  obtain ⟨s,hc,hD,hs,_⟩ := Chain.construct m a ha b
  obtain ⟨L,hdet,hh⟩ := ((Shift.along_det a ha s).and (Shift.along_height a ha s hs)).exists
  have hs' : Strict (point (Shift.along s (a*L))) := by rwa [Shift.along_point]
  refine ⟨Shift.along s (a*L), fun i => (Shift.along_class a s L i).trans (hc i), ?_, hs',
    hdet, Shift.moved_strict _ hs' hdet,hh⟩
  rwa [Shift.along_prod]

#print axioms shift
end Sharp
