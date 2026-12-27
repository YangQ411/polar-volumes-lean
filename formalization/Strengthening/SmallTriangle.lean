
import Toric.Bend
import Strengthening.Small

noncomputable section
namespace Strengthening
open Sharp RoundTwo PolarVolumes.Area Set MeasureTheory

def triMap (X Y : ℝ) : Cov.Mat := !![1,X;0,Y]
def unitBody := hull (point (0 : Param 0 ℤ))

theorem triImage (X Y : ℝ) :
    Cov.act (triMap X Y) 0 '' unitBody =
    convexHull ℝ ({![0,0],![1,0],![X,Y]} : Set Plane) := by
  rw [unitBody,hull,Cov.hull]
  apply congrArg (convexHull ℝ)
  rw [← Set.range_comp]
  have h : Cov.act (triMap X Y) 0 ∘ (castV ∘ point (0 : Param 0 ℤ)) =
      (![![X,Y],![0,0],![1,0]] : Fin 3 → Plane) := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Function.comp, Cov.act, triMap, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct,Fin.sum_univ_two,castV,point,xx,uu]
  rw [h]
  ext x
  simp [or_comm,or_left_comm]

theorem triangle_compare (P : Set Plane) (z : Plane) (hm : Cov.minAt P z)
    (X Y : ℝ) (hy : 0 < Y)
    (h : convexHull ℝ ({![0,0],![1,0],![X,Y]} : Set Plane) ⊆ P) :
    ∃ w, Cov.minAt (convexHull ℝ ({![0,0],![1,0],![X,Y]} : Set Plane)) w ∧
      w ∈ interior P ∧
      Minimum.area (convexHull ℝ ({![0,0],![1,0],![X,Y]} : Set Plane)) w = 27/(2*Y) ∧
      Minimum.area P z ≤ Minimum.area P w ∧ Minimum.area P w ≤ 27/(2*Y) := by
  rw [← triImage] at h ⊢
  have hd : (triMap X Y).det = Y := by simp [triMap,Matrix.det_fin_two]
  have hn : (triMap X Y).det ≠ 0 := hd.symm ▸ hy.ne'
  let w := Cov.act (triMap X Y) 0 Tri.center
  have hw : Cov.minAt (Cov.act (triMap X Y) 0 '' unitBody) w :=
    (Cov.minAt_iff _ _ _ hn _).mpr triangle.2.2.1
  have hwP := interior_mono h hw.1
  have he : Minimum.area (Cov.act (triMap X Y) 0 '' unitBody) w = 27/(2*Y) := by
    rw [show w = Cov.act (triMap X Y) 0 Tri.center from rfl,Cov.change_area _ _ _ hn,hd,
      abs_of_pos hy,show Minimum.area unitBody Tri.center = 27/2 from triangle.2.2.2.1]
    ring
  refine ⟨w,hw,hwP,he,hm.2 hwP,?_⟩
  rw [← he]
  have le : Cov.body P w ⊆ Cov.body (Cov.act (triMap X Y) 0 '' unitBody) w :=
    fun _ hb x hx => hb x (h hx)
  have hf : volume (Cov.body (Cov.act (triMap X Y) 0 '' unitBody) w) ≠ ⊤ := by
    intro eq
    change (volume (Cov.body (Cov.act (triMap X Y) 0 '' unitBody) w)).toReal = _ at he
    rw [eq,ENNReal.toReal_top] at he
    exact (ne_of_lt (show (0:ℝ) < 27 / (2*Y) by positivity)) he
  exact ENNReal.toReal_mono hf (measure_mono le)

theorem admissible_pos {n : ℕ} (hn : 3 ≤ n) {p : Fin n → V ℤ} (hp : Admissible p)
    {z : Plane} (hm : Cov.minAt (hull p) z) : 0 < Minimum.area (hull p) z := by
  have hcount : Nonempty (Fin n ≃ (hull p).extremePoints ℝ) := by
    rw [← hp.extreme]
    exact ⟨Equiv.ofInjective _ hp.inj⟩
  have hq : ∀ x ∈ Set.range (castV ∘ p), ∀ i, ∃ a : ℤ, (a : ℝ) = x i := by
    rintro _ ⟨j,rfl⟩ i
    fin_cases i
    · exact ⟨(p j).1,rfl⟩
    exact ⟨(p j).2,rfl⟩
  exact ((Bound.lattice (Set.finite_range _) hq hp.inside hn hcount).2 z hm.1 hm.2).1

theorem I3_triangle {ι : Type} [Fintype ι] [Nonempty ι] (F : Fan ι)
    (X Y : ℝ) (hy : 0 < Y)
    (h : convexHull ℝ ({![0,0],![1,0],![X,Y]} : Set Plane) ⊆ F.body) :
    let P := F.body
    ∃ z w, Cov.minAt P z ∧ Cov.minAt (convexHull ℝ ({![0,0],![1,0],![X,Y]} : Set Plane)) w ∧
      w ∈ interior P ∧
      Minimum.area (convexHull ℝ ({![0,0],![1,0],![X,Y]} : Set Plane)) w = 27/(2*Y) ∧
      0 < Minimum.area P z ∧ Minimum.area P z ≤ Minimum.area P w ∧
      Minimum.area P w ≤ 27/(2*Y) ∧ volume (Cov.body P w) ≠ ⊤ ∧
      volume (Cov.body P z) ≠ ⊤ ∧
      volume (Cov.body (convexHull ℝ ({![0,0],![1,0],![X,Y]} : Set Plane)) w) ≠ ⊤ := by
  have hd : (triMap X Y).det ≠ 0 := by simpa [triMap,Matrix.det_fin_two] using hy.ne'
  have ht : Cov.minAt (Cov.act (triMap X Y) 0 '' unitBody)
      (Cov.act (triMap X Y) 0 Tri.center) :=
    (Cov.minAt_iff _ _ _ hd _).mpr triangle.2.2.1
  rw [triImage] at ht
  obtain ⟨z,hm,_⟩ := F.uniqueMinimum ⟨_,interior_mono h ht.1⟩
  have hv : 0 < Minimum.area F.body z := Minimum.positive F z hm.1
  obtain ⟨w,hw,hi,he,a,b⟩ := triangle_compare F.body z hm X Y hy h
  have fin (B : Set Plane) (x : Plane) (hp : 0 < Minimum.area B x) :
      volume (Cov.body B x) ≠ ⊤ := by
    intro eq
    change 0 < (volume (Cov.body B x)).toReal at hp
    simp [eq] at hp
  exact ⟨z,w,hm,hw,hi,he,hv,a,b,fin _ _ (hv.trans_le a),fin _ _ hv,fin _ _ (by rw [he]; positivity)⟩

theorem tall_upper {k T : ℕ} (s : Param k ℤ) (z : Plane) (j : Fin (k+3)) (hj : 2 < j.val)
    (hw : Sharp.Witness (k+3) (hull (point s)) z)
    (ht : Toric.Tall T (point s)) (ε : ℝ)
    (hb : ∀ X Y : ℤ, 1 < X → (T:ℤ)*(X-1) < Y →
      (T:ℤ) < Y ∧ (0:ℝ) < Y ∧ 1/(Y:ℝ) < ε) :
    2 * Minimum.area (hull (point s)) z / 27 ≤ 1/((point s j).2:ℝ) ∧
      1/((point s j).2:ℝ) < ε := by
  obtain ⟨hx,hy⟩ := ht j hj
  obtain ⟨_,hp,he⟩ := hb _ _ hx hy
  let p := point s
  let X : ℝ := (p j).1
  let Y : ℝ := (p j).2
  have hc : convexHull ℝ ({![0,0],![1,0],![X,Y]} : Set Plane) ⊆ hull p := by
    apply convexHull_mono
    intro x hx'
    simp only [mem_insert_iff,mem_singleton_iff] at hx'
    rcases hx' with rfl|rfl|rfl
    · exact ⟨iO k,by simp [p,(anchors s).2.1,castV]⟩
    · exact ⟨iX k,by simp [p,(anchors s).2.2,castV]⟩
    · exact ⟨j,rfl⟩
  obtain ⟨w,_,_,_,a,b⟩ := triangle_compare _ z hw.2.2.1 X Y hp hc
  have h := a.trans b
  change 1 / Y < ε at he
  have eq : 27 / (2*Y) = 27 / 2 * (1/Y) := by ring
  rw [eq] at h
  exact ⟨by change _ ≤ 1/Y; linarith,he⟩

theorem I3_height (k h : ℕ) (hk : 1 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∃ T : ℕ, 2*k^2+k+1+h ≤ T ∧ 1/ε < (T:ℝ) ∧
      ∃ (s : Param k ℤ) (z : Plane), Strict (point s) ∧
        Admissible (point s) ∧ UnitCorner (point s) ∧
        Sharp.Witness (k+3) (hull (point s)) z ∧ Toric.Tall T (point s) ∧
        0 < 2 * Minimum.area (hull (point s)) z / 27 ∧
        2 * Minimum.area (hull (point s)) z / 27 < ε ∧
        ∀ j : Fin (k+3), 2 < j.val → (T:ℤ) < (point s j).2 ∧
          2 * Minimum.area (hull (point s)) z / 27 ≤ 1/((point s j).2:ℝ) ∧
          1/((point s j).2:ℝ) < ε := by
  obtain ⟨T,ht,ht',hb⟩ := height_threshold k h ε he
  obtain ⟨s,z,hs,hw,hT⟩ := Toric.tall_minimizer k T hk
  have hv := admissible_pos (by omega) (model hs).1 hw.2.2.1
  refine ⟨T,ht,ht',s,z,hs,(model hs).1,(model hs).2,hw,hT,by positivity,?_,?_⟩
  · obtain ⟨a,b⟩ := tall_upper s z ⟨3,by omega⟩ (by change 2 < (3:ℕ); decide) hw hT ε hb
    exact a.trans_lt b
  intro j hj
  obtain ⟨a,b⟩ := hT j hj
  exact ⟨(hb _ _ a b).1,tall_upper s z j hj hw hT ε hb⟩

end Strengthening
