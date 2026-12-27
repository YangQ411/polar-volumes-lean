import Wach.R13_COORDINATES
import Mathlib.Data.List.FinRange

noncomputable section
namespace Strengthening
open Wach
variable {ι : Type*} {n : ℕ}

/-- Sum over pairs of positions in increasing order. -/
noncomputable def pairs (f : ι → ι → ℝ) : List ι → ℝ
  | [] => 0
  | i :: l => (l.map (f i)).sum + pairs f l

/-- Sum over triples of positions in increasing order. -/
noncomputable def triples (f : ι → ι → ι → ℝ) : List ι → ℝ
  | [] => 0
  | i :: l => pairs (f i) l + triples f l

def minor (p : ι → Pt ℝ) (t : ι → ℝ) (i j k : ι) :=
  |det (p j - p i) (p k - p i)| * t i * t j * t k

def F (p : Fin n → Pt ℝ) (t : Fin n → ℝ) :=
  triples (minor p t) (List.finRange n)

theorem pairs_smul (f : ι → ι → ℝ) (r : ℝ) (l : List ι) :
    pairs (fun i j => r * f i j) l = r * pairs f l := by
  induction l with
  | nil => simp [pairs]
  | cons i l ih =>
    rw [pairs,pairs,ih,mul_add]
    congr 1
    clear ih
    induction l with
    | nil => simp
    | cons a l h =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,h,mul_add]

theorem triples_smul (f : ι → ι → ι → ℝ) (r : ℝ) (l : List ι) :
    triples (fun i j k => r * f i j k) l = r * triples f l := by
  induction l with
  | nil => simp [triples]
  | cons i l ih => rw [triples,triples,ih,pairs_smul (f i),mul_add]

theorem F_affine (B : Affine) (p : Fin n → Pt ℝ) (t : Fin n → ℝ) :
    F (B.act ∘ p) t = |B.determinant| * F p t := by
  have h : minor (B.act ∘ p) t = fun i j k => |B.determinant| * minor p t i j k := by
    funext i j k
    have d : det (B.act (p j) - B.act (p i)) (B.act (p k) - B.act (p i)) =
        B.determinant * det (p j - p i) (p k - p i) := by
      simp [Affine.determinant, Affine.act, Affine.linear, det]
      ring
    simp only [minor, Function.comp_apply,d,abs_mul]
    ring
  unfold F
  rw [h, triples_smul]

theorem pairs_perm (f : ι → ι → ℝ) (hs : ∀ i j, f i j = f j i)
    {l m : List ι} (h : l.Perm m) : pairs f l = pairs f m := by
  induction h with
  | nil => rfl
  | cons i h ih => rw [pairs,pairs,(h.map _).sum_eq,ih]
  | swap x y l => simp only [pairs,List.map_cons,List.sum_cons]; rw [hs y x]; ring
  | trans _ _ ih jk => exact ih.trans jk

theorem triples_perm (f : ι → ι → ι → ℝ)
    (hs : ∀ i j k, f i j k = f i k j) (ht : ∀ i j, f i j = f j i)
    {l m : List ι} (h : l.Perm m) : triples f l = triples f m := by
  induction h with
  | nil => rfl
  | cons i h ih => rw [triples,triples,pairs_perm _ (hs i) h,ih]
  | swap x y l => simp only [triples,pairs]; rw [ht y x]; ring
  | trans _ _ ih jk => exact ih.trans jk

theorem pairs_map (f : ι → ι → ℝ) (v : ι → ι) (l : List ι) :
    pairs (fun i j => f (v i) (v j)) l = pairs f (l.map v) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,pairs,pairs,ih,List.map_map]; rfl

theorem triples_map (f : ι → ι → ι → ℝ) (v : ι → ι) (l : List ι) :
    triples (fun i j k => f (v i) (v j) (v k)) l = triples f (l.map v) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,triples,triples,ih,pairs_map (f (v i))]

theorem F_relabel (v : Equiv.Perm (Fin n)) (p : Fin n → Pt ℝ) (t : Fin n → ℝ) :
    F (p ∘ v) (t ∘ v) = F p t := by
  change triples (fun i j k => minor p t (v i) (v j) (v k)) _ = _
  rw [triples_map (minor p t) v]
  apply triples_perm
  · intro i j k
    have e : det (p j - p i) (p k - p i) = -det (p k - p i) (p j - p i) := by
      simp [det]; ring
    rw [minor,minor,e,abs_neg]; ring
  · intro i j
    funext k
    have e : det (p j - p i) (p k - p i) = -det (p i - p j) (p k - p j) := by
      simp [det]; ring
    rw [minor,minor,e,abs_neg]; ring
  · exact v.map_finRange_perm

end Strengthening
