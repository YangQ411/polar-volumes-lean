import Strengthening.CubicBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.List.Chain

noncomputable section
namespace Strengthening
open Wach
variable {ι : Type*} (q : ι → Pt ℝ)

theorem index_three (i j k : ι) (hij : 0 < det (q i) (q j)) :
    IndexOne q [i,j,k] := by
  refine ⟨{toFun := fun t => t k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl},
    fun t hc hk _ => ?_⟩
  change t k = 0 at hk
  have h₁ := congrArg Prod.fst hc
  have h₂ := congrArg Prod.snd hc
  simp [steps,displacement,hk] at h₁ h₂
  have hi : t i = 0 := by
    apply (mul_eq_zero.mp (show t i * det (q i) (q j) = 0 from ?_)).resolve_right hij.ne'
    unfold det
    linear_combination (q j).2 * h₁ - (q j).1 * h₂
  have hj : t j = 0 := by
    apply (mul_eq_zero.mp (show t j * det (q i) (q j) = 0 from ?_)).resolve_right hij.ne'
    unfold det
    linear_combination (q i).1 * h₂ - (q i).2 * h₁
  simp [hi,hj,hk]

theorem index_four (i j k r : ι) (hij : 0 < det (q i) (q j))
    (hjk : 0 < det (q j) (q k)) (hri : 0 < det (q r) (q i))
    (hik : det (q i) (q k) = 0) : IndexOne q [i,j,k,r] := by
  refine ⟨{toFun := fun t => det (q i) (q j) * t i + det (q j) (q k) * t k + t j,
           map_add' := by intro u v; simp; ring, map_smul' := by intro c u; simp; ring},
    fun t hc hf hQ => ?_⟩
  change det (q i) (q j) * t i + det (q j) (q k) * t k + t j = 0 at hf
  have h₁ := congrArg Prod.fst hc
  have h₂ := congrArg Prod.snd hc
  simp [steps,displacement] at h₁ h₂
  have he : area (steps q t [i,j,k,r]) = -(t j)^2 := by
    simp [steps,area,displacement,det]
    unfold det at hf hik
    linear_combination t j * hf + t i * t k * hik + (t r * (q r).2) * h₁ - (t r * (q r).1) * h₂
  rw [he] at hQ
  have hj : t j = 0 := by nlinarith
  have hr : t r = 0 := by
    apply (mul_eq_zero.mp (show t r * det (q r) (q i) = 0 from ?_)).resolve_right hri.ne'
    unfold det at hik ⊢
    rw [hj] at h₁ h₂
    linear_combination (q i).2 * h₁ - (q i).1 * h₂ + t k * hik
  have hd : t i * det (q i) (q j) - t k * det (q j) (q k) = 0 := by
    unfold det
    rw [hj,hr] at h₁ h₂
    linear_combination (q j).2 * h₁ - (q j).1 * h₂
  have hi : t i = 0 := by
    apply (mul_eq_zero.mp (show t i * det (q i) (q j) = 0 from ?_)).resolve_right hij.ne'
    linarith
  have hk : t k = 0 := by
    apply (mul_eq_zero.mp (show t k * det (q j) (q k) = 0 from ?_)).resolve_right hjk.ne'
    linarith
  simp [hi,hj,hk,hr]

def path (a : ι) (l : List ι) (b : ι) :=
  List.IsChain (fun i j => 0 < det (q i) (q j)) (a :: (l ++ [b]))

@[simp] theorem path_nil (a b : ι) : path q a [] b ↔ 0 < det (q a) (q b) := by
  simp [path]

@[simp] theorem path_cons (a i : ι) (l : List ι) (b : ι) :
    path q a (i::l) b ↔ 0 < det (q a) (q i) ∧ path q i l b := by
  simp [path,List.isChain_cons_cons]

theorem path_last (a : ι) (l : List ι) (i b : ι) :
    path q a (l ++ [i]) b ↔ path q a l i ∧ 0 < det (q i) (q b) := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih => simp [ih,and_assoc]

/-- The four-point identity forcing a positive skip over the final index
when the first skip is nonpositive and the two candidates are distinct. -/
theorem skip_det (u v w x : Pt ℝ)
    (h₁ : 0 < det u v) (h₂ : det u w ≤ 0)
    (h₃ : 0 < det (v-u) (w-u)) (h₄ : 0 < det (v-u) (x-u))
    (h₅ : 0 < det (w-u) (x-u)) : 0 < det x u := by
  apply pos_of_mul_pos_right _ h₃.le
  have e : det (v-u) (w-u) * det x u =
      det u v * det (w-u) (x-u) - det u w * det (v-u) (x-u) := by
    simp [det]; ring
  rw [e]
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg h₂ h₄.le).trans_lt (mul_pos h₁ h₅))

def fan (a : ι) (l : List ι) := l.Pairwise (fun i j => 0 < det (q i - q a) (q j - q a))

theorem delete_last (a : ι) (l : List ι) (k r : ι)
    (hn : (a::(l ++ [k,r])).Nodup)
    (hkr : 0 < det (q k) (q r)) (hra : 0 < det (q r) (q a))
    (hka : 0 < det (q k) (q a))
    (ih : IndexOne q (a::(l ++ [k]))) : IndexOne q (a::(l ++ [k,r])) := by
  have h : (k::r::a::l).Nodup := by
    exact (show ((a::l) ++ [k,r]).Perm ([k,r] ++ (a::l)) from List.perm_append_comm).nodup_iff.mp hn
  have h' := index_rotate q [k] (a::l) ih
  exact index_rotate q (a::l) [k,r] (delete_one q k r a l h hkr hra hka h')

theorem list_index (a : ι) (l : List ι) (hn : (a::l).Nodup) (hsize : 2 ≤ l.length)
    (hp : path q a l a) (hf : fan q a l) : IndexOne q (a::l) := by
  have wf : WellFounded (fun u v : List ι => u.length < v.length) := (measure List.length).wf
  induction l using wf.induction with
  | _ l ih =>
    match l with
    | [] => simp at hsize
    | [_] => simp at hsize
    | [j,k] => exact index_three q a j k ((path_cons ..).mp hp).1
    | j::k::r::l =>
      have hp' := (path_cons ..).mp hp
      have hp'' := (path_cons ..).mp hp'.2
      have hfirst := hp'.1
      have hnext := hp''.1
      by_cases h : 0 < det (q a) (q k)
      · apply delete_one q a j k (r::l) hn hfirst hnext h
        apply ih (k::r::l) (by simp)
        · exact hn.sublist ((List.Sublist.refl _).cons j |>.cons_cons a)
        · simp
        · exact (path_cons ..).mpr ⟨h,hp''.2⟩
        · exact List.Pairwise.of_cons hf
      · have hle := le_of_not_gt h
        cases l using List.reverseRecOn with
        | nil =>
          simp only [path_cons,path_nil] at hp
          rcases hle.eq_or_lt with he | he
          · exact index_four q a j k r hfirst hnext hp.2.2.2 he
          · have hd : 0 < det (q k) (q a) := by
              unfold det at he ⊢
              linarith
            apply delete_last q a [j] k r hn hp.2.2.1 hp.2.2.2 hd
            exact index_three q a j k hfirst
        | append_singleton l y =>
          obtain ⟨m,x,hx⟩ : ∃ m x, r::l = m ++ [x] := by
            generalize hh : r::l = s
            cases s using List.reverseRecOn with
            | nil => contradiction
            | append_singleton m x => exact ⟨m,x,rfl⟩
          have he : r::(l ++ [y]) = m ++ [x,y] := by
            rw [← List.cons_append,hx,List.append_assoc]
            rfl
          rw [he] at hn hp hf ih ⊢
          have ht := hf
          simp only [fan,List.pairwise_cons] at ht
          have hax : 0 < det (q x) (q a) :=
            skip_det _ _ _ _ hfirst hle (ht.1 k (by simp)) (ht.1 x (by simp))
              (ht.2.1 x (by simp))
          let d := j::k::m
          change path q a (d ++ [x,y]) a at hp
          rw [show d ++ [x,y] = d ++ [x] ++ [y] by simp] at hp
          obtain ⟨hp1,hya⟩ := (path_last ..).mp hp
          obtain ⟨hp2,hxy⟩ := (path_last ..).mp hp1
          apply delete_last q a d x y hn hxy hya hax
          apply ih (d ++ [x]) (by simp [d])
          · change (a::(d ++ [x,y])).Nodup at hn
            rw [show d ++ [x,y] = d ++ [x] ++ [y] by simp] at hn
            exact hn.sublist ((List.sublist_append_left _ _).cons_cons a)
          · simp [d]
          · exact (path_last ..).mpr ⟨hp2,hax⟩
          · change fan q a (d ++ [x,y]) at hf
            rw [show d ++ [x,y] = d ++ [x] ++ [y] by simp] at hf
            exact (List.pairwise_append.mp hf).1

end Strengthening
