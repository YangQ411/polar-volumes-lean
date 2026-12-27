import Wach.R13_COORDINATES
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Embedded fields of normalized and scaled tuples, including irrational scale. -/
noncomputable section
namespace Strengthening
open Wach IntermediateField
variable {n : ℕ} [NeZero n]

def tupleField (u : Fin n → ℝ) := IntermediateField.adjoin ℚ (Set.range u)

omit [NeZero n] in
theorem tupleField_le {u : Fin n → ℝ} {K : IntermediateField ℚ ℝ} :
    tupleField u ≤ K ↔ ∀ i, u i ∈ K := by
  rw [tupleField,IntermediateField.adjoin_le_iff]
  exact Set.range_subset_iff

omit [NeZero n] in
theorem tuple_entry (u : Fin n → ℝ) (i : Fin n) : u i ∈ tupleField u :=
  tupleField_le.mp le_rfl i

omit [NeZero n] in
theorem scaled_field (u : Fin n → ℝ) (hu : total u = 1) (s : ℝ) (hs : s ≠ 0) :
    tupleField (fun i => s * u i) = ℚ⟮s⟯ ⊔ tupleField u := by
  let K := tupleField (fun i => s * u i)
  have hm : s ∈ K := by
    have h : ∑ i, s * u i ∈ K := K.sum_mem fun i _ => tuple_entry _ i
    rw [← Finset.mul_sum,show ∑ i, u i = 1 from hu,mul_one] at h
    exact h
  apply le_antisymm
  · apply tupleField_le.mpr
    intro i
    exact IntermediateField.mul_mem _ (le_sup_left (a := ℚ⟮s⟯) (b := tupleField u)
      (mem_adjoin_simple_self ℚ s)) (le_sup_right (a := ℚ⟮s⟯) (b := tupleField u) (tuple_entry u i))
  · refine sup_le (adjoin_simple_le_iff.mpr hm) (tupleField_le.mpr fun i => ?_)
    have h := K.div_mem (show s * u i ∈ K from tuple_entry _ i) hm
    rwa [mul_div_cancel_left₀ _ hs] at h

def param (P : Frame ℝ n) (s : ℝ) (z : Pt ℝ) (i : Fin n) := s * P.prob z i

theorem prob_covariance (P Q : Frame ℝ n) (B : Affine)
    (v f : Equiv.Perm (Fin n)) (r : Fin n → ℝ)
    (hp : P.Genuine) (hq : Q.Genuine) (hb : B.determinant ≠ 0)
    (hl : Labelled v f) (hr : ∀ i, 0 < r i)
    (hc : ∀ x i, Q.slack (B.act x) i = r i * P.slack x (f i))
    (z : Pt ℝ) (hz : P.Inside z) (s : ℝ) :
    Q.polarArea (B.act z) = |B.determinant|⁻¹ * P.polarArea z ∧
    ∀ i, param Q s (B.act z) i = param P s z (v i) := by
  obtain ⟨area,_,_,_,_,h⟩ := R13_COORDINATES.{0,0} P Q B v f r hp hq hb hl hr hc
  have hv := (P.interior_model hp hz).2.2.2.1
  have he := (h z 0 hv).2.2.2.2.1
  exact ⟨(area z hz).2.1, fun i => congrArg (s * ·) (he i)⟩

theorem prob_fields (F : Frame ℚ n) (hF : F.Genuine)
    (s : ℝ) (hs : 0 < s) (z : Pt ℝ) (hz : (F.map (algebraMap ℚ ℝ)).Inside z) :
    let P := F.map (algebraMap ℚ ℝ)
    tupleField (fun i => param P s z i / s) = IntermediateField.adjoin ℚ {z.1,z.2} ∧
    tupleField (param P s z) = IntermediateField.adjoin ℚ {s,z.1,z.2} := by
  let P := F.map (algebraMap ℚ ℝ)
  let K := IntermediateField.adjoin ℚ {z.1,z.2}
  have hp : P.Genuine := F.map_genuine_real hF _ (by
    intro a b h
    change (a : ℝ) < (b : ℝ)
    exact_mod_cast h)
  obtain ⟨_,ha,_,_,_,ht⟩ := P.interior_model hp hz
  have hx : z.1 ∈ K := subset_adjoin ℚ _ (by simp)
  have hy : z.2 ∈ K := subset_adjoin ℚ _ (by simp)
  have hsl (i : Fin n) : P.slack z i ∈ K :=
    K.add_mem (K.algebraMap_mem (F.c i)) (K.add_mem
      (K.mul_mem (K.algebraMap_mem (F.w i).1) hx)
      (K.mul_mem (K.algebraMap_mem (F.w i).2) hy))
  have hai (i : Fin n) : P.Ai z i ∈ K := by
    have hk : P.k i ∈ K := by
      rw [show P.k i = algebraMap ℚ ℝ (F.k i) from F.map_k _ i]
      exact K.algebraMap_mem _
    exact K.mul_mem hk (K.prod_mem fun j _ => hsl j)
  have hq : tupleField (P.prob z) = K := by
    apply le_antisymm
    · exact tupleField_le.mpr fun i => K.div_mem (hai i) (K.sum_mem fun j _ => hai j)
    · let L := tupleField (P.prob z)
      have hb := P.precision hp.size hp.incident z ha.ne'
      have h₁ : z.1 ∈ L := by
        rw [← hb]
        change (∑ i, P.prob z i * (P.v i).1) ∈ L
        apply L.sum_mem
        exact fun i _ => L.mul_mem (tuple_entry _ i) (L.algebraMap_mem (F.v i).1)
      have h₂ : z.2 ∈ L := by
        rw [← hb]
        change (∑ i, P.prob z i * (P.v i).2) ∈ L
        apply L.sum_mem
        exact fun i _ => L.mul_mem (tuple_entry _ i) (L.algebraMap_mem (F.v i).2)
      exact IntermediateField.adjoin_le_iff.mpr (by
        intro x hx
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact h₁
        · exact h₂)
  have hn : (fun i => param P s z i / s) = P.prob z :=
    funext fun i => mul_div_cancel_left₀ _ hs.ne'
  refine ⟨(congrArg tupleField hn).trans hq, ?_⟩
  change tupleField (fun i => s * P.prob z i) = _
  rw [scaled_field _ ht _ hs.ne',hq]
  rw [← Set.singleton_union,IntermediateField.adjoin_union]

end Strengthening

namespace Strengthening
open Wach
variable {n : ℕ} [NeZero n]

def edgeFrame {K : Type} [CommRing K] (p : Fin n → Pt K) : Frame K n where
  v i := p (i+1)
  w i := ((p i).2-(p (i+1)).2, (p (i+1)).1-(p i).1)
  c i := det (p i) (p (i+1))
  sense := 1

theorem edge_slack {K : Type} [CommRing K] (p : Fin n → Pt K) (z : Pt K) (i : Fin n) :
    (edgeFrame p).slack z i = det (p (i+1) - p i) (z - p i) := by
  simp [Frame.slack,edgeFrame,det,dot]; ring

theorem edge_turn {K : Type} [CommRing K] (p : Fin n → Pt K) (i : Fin n) :
    (edgeFrame p).k i = det (p (i+1)-p i) (p (i+1+1)-p i) := by
  simp [Frame.k,edgeFrame,det]; ring

theorem edge_genuine {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Fin n → Pt K) (hn : 3 ≤ n)
    (h : ∀ i j : Fin n, j ≠ i → j ≠ i+1 → 0 < det (p (i+1)-p i) (p j-p i)) :
    (edgeFrame p).Genuine := by
  refine ⟨hn,Or.inl rfl,?_,?_,?_⟩
  · intro i
    simp [edge_slack,show (edgeFrame p).v i = p (i+1) from rfl,det]
    ring
  · intro i j hji hji'
    rw [edge_slack]
    exact h j (i+1) (Ne.symm hji') (fun he => hji (add_right_cancel he).symm)
  · intro i
    rw [edge_turn]
    apply h
    · intro he
      have e : (1:Fin n)+1 = 0 := add_left_cancel ((add_assoc i 1 1).symm.trans (he.trans (add_zero i).symm))
      have ev := congrArg Fin.val e
      simp [Fin.val_add,Nat.mod_eq_of_lt (show 1 < n by omega),
        Nat.mod_eq_of_lt (show 1+1 < n by omega)] at ev
    · exact step_ne hn _

def liftDet (a b c : Pt ℝ) := det (b-a) (c-a)

def hdet (p : Fin n → Pt ℝ) (s : ℝ) (z : Pt ℝ) (i : Fin n) :=
  det (p i) (p (i+1))*s + det (p (i+1)) (s • z) + det (s • z) (p i)

def ell (p : Fin n → Pt ℝ) (s : ℝ) (z : Pt ℝ) (i : Fin n) :=
  liftDet (p (i-1)) (p i) (p (i+1)) / (hdet p s z (i-1) * hdet p s z i)

def psi (p : Fin n → Pt ℝ) (s : ℝ) (z : Pt ℝ) (i : Fin n) :=
  s * ell p s z i / total (ell p s z)

variable (p : Fin n → Pt ℝ) (s : ℝ) (z : Pt ℝ)
theorem hdet_eq (i : Fin n) : hdet p s z i = s * (edgeFrame p).slack z i := by
  rw [edge_slack]; simp [hdet,det]; ring

theorem lift_turn (i : Fin n) :
    liftDet (p (i-1)) (p i) (p (i+1)) = (edgeFrame p).k (i-1) := by
  rw [edge_turn,sub_add_cancel]; rfl

theorem ell_cell (hp : (edgeFrame p).Genuine) (hs : 0 < s)
    (hz : (edgeFrame p).Inside z) (i : Fin n) :
    ell p s z (i+1) = (edgeFrame p).Ai z i / (s^2 * (edgeFrame p).D z) := by
  let P := edgeFrame p
  have hd : (∏ j ∈ others i, P.slack z j) * P.slack z (i+1) * P.slack z i = P.D z := by
    rw [(P.twoOmissions hp.size z i).1]
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have ht : 0 < ∏ j ∈ others i, P.slack z j := Finset.prod_pos fun _ _ => hz _
  have hi : 0 < P.slack z i := hz _
  have hj : 0 < P.slack z (i+1) := hz _
  rw [ell,lift_turn,add_sub_cancel_right,hdet_eq,hdet_eq]
  change P.k i / (s * P.slack z i * (s * P.slack z (i+1))) = P.Ai z i / (s^2 * P.D z)
  rw [← hd,Frame.Ai]
  field_simp

theorem ell_total (hp : (edgeFrame p).Genuine) (hs : 0 < s)
    (hz : (edgeFrame p).Inside z) :
    total (ell p s z) = (edgeFrame p).A z / (s^2 * (edgeFrame p).D z) := by
  rw [total,← cycleSum (ell p s z)]
  simp_rw [ell_cell p s z hp hs hz]
  rw [← Finset.sum_div]; rfl

theorem psi_shift (hp : (edgeFrame p).Genuine) (hs : 0 < s)
    (hz : (edgeFrame p).Inside z) (i : Fin n) :
    psi p s z (i+1) = s * (edgeFrame p).prob z i := by
  obtain ⟨_,ha,hd,_⟩ := (edgeFrame p).interior_model hp hz
  rw [psi,ell_cell p s z hp hs hz,ell_total p s z hp hs hz,Frame.prob]
  field_simp

end Strengthening

namespace Strengthening
open Wach
variable {n : ℕ} [NeZero n] (p : Fin n → Pt ℝ) (s : ℝ) (z : Pt ℝ)

theorem psi_unit (hp : (edgeFrame p).Genuine) (hs : 0 < s)
    (hz : (edgeFrame p).Inside z) (i : Fin n) :
    psi p s z i = s * ell p 1 z i / total (ell p 1 z) := by
  have h := psi_shift p 1 z hp one_pos hz (i-1)
  rw [sub_add_cancel,psi,one_mul,one_mul] at h
  have e := psi_shift p s z hp hs hz (i-1)
  rw [sub_add_cancel] at e
  rw [e,← h,mul_div_assoc]

theorem II1_formula (hp : (edgeFrame p).Genuine) (hs : 0 < s)
    (hz : (edgeFrame p).Inside z) :
    (∀ i, hdet p s z i = s * (edgeFrame p).slack z i ∧ 0 < hdet p s z i ∧
      liftDet (p (i-1)) (p i) (p (i+1)) = (edgeFrame p).k (i-1) ∧
      0 < ell p s z i) ∧
    0 < total (ell p s z) ∧
    total (ell p s z) = 2 * (edgeFrame p).polarArea z / s^2 ∧
    (∀ i, 0 < psi p s z i ∧ psi p s z i / s = (edgeFrame p).prob z (i-1)) ∧
    total (psi p s z) = s ∧
    (∑ i, psi p s z i * (p i).1) = s * z.1 ∧
    (∑ i, psi p s z i * (p i).2) = s * z.2 := by
  let P := edgeFrame p
  obtain ⟨_,ha,hd,_,hpos,ht⟩ := P.interior_model hp hz
  have hh (i) : 0 < hdet p s z i := by rw [hdet_eq]; exact mul_pos hs (hz i)
  have hE (i) : 0 < ell p s z i := by
    rw [ell,lift_turn]
    exact div_pos (hp.turn _) (mul_pos (hh _) (hh _))
  have hb := P.precision hp.size hp.incident z ha.ne'
  have hx : (∑ i, P.prob z i * (p (i+1)).1) = z.1 := congrArg Prod.fst hb
  have hy : (∑ i, P.prob z i * (p (i+1)).2) = z.2 := congrArg Prod.snd hb
  refine ⟨fun i => ⟨hdet_eq p s z i,hh i,lift_turn p i,hE i⟩,
    Finset.sum_pos (fun i _ => hE i) Finset.univ_nonempty,?_,?_,?_,?_,?_⟩
  · rw [ell_total p s z hp hs hz,Frame.area_formula _ hp z hz]
    field_simp
  · intro i
    have e := psi_shift p s z hp hs hz (i-1)
    rw [sub_add_cancel] at e
    rw [e]
    exact ⟨mul_pos hs (hpos _),mul_div_cancel_left₀ _ hs.ne'⟩
  · rw [total,← cycleSum (psi p s z)]
    simp_rw [psi_shift p s z hp hs hz]
    rw [← Finset.mul_sum,show (∑ i, (edgeFrame p).prob z i) = 1 from ht,mul_one]
  · rw [← cycleSum (fun i => psi p s z i * (p i).1)]
    simp_rw [psi_shift p s z hp hs hz,mul_assoc]
    rw [← Finset.mul_sum,hx]
  · rw [← cycleSum (fun i => psi p s z i * (p i).2)]
    simp_rw [psi_shift p s z hp hs hz,mul_assoc]
    rw [← Finset.mul_sum,hy]

def realVertices (q : Fin n → Pt ℚ) (i : Fin n) : Pt ℝ := ((q i).1,(q i).2)

theorem edge_map (q : Fin n → Pt ℚ) :
    (edgeFrame q).map (algebraMap ℚ ℝ) = edgeFrame (realVertices q) := by
  simp [Frame.map,edgeFrame,realVertices,det]

theorem rotate_tuple (u : Fin n → ℝ) :
    tupleField (fun i => u (i+1)) = tupleField u := by
  have e : Set.range (fun i => u (i+1)) = Set.range u := by
    ext x
    exact ⟨by rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩,by rintro ⟨i,rfl⟩; exact ⟨i-1,by simp only [sub_add_cancel]⟩⟩
  rw [tupleField,tupleField,e]

theorem II1_fields (q : Fin n → Pt ℚ) (hq : (edgeFrame q).Genuine) (s : ℝ) (hs : 0 < s)
    (z : Pt ℝ) (hz : (edgeFrame (realVertices q)).Inside z) :
    tupleField (fun i => psi (realVertices q) s z i / s) = IntermediateField.adjoin ℚ {z.1,z.2} ∧
    tupleField (psi (realVertices q) s z) = IntermediateField.adjoin ℚ {s,z.1,z.2} := by
  have hr := (edgeFrame q).map_genuine_real hq (algebraMap ℚ ℝ) (by
    intro a b h
    change (a : ℝ) < (b : ℝ)
    exact_mod_cast h)
  rw [edge_map] at hr
  have h := prob_fields (edgeFrame q) hq s hs z (by rw [edge_map]; exact hz)
  rw [edge_map] at h
  rw [← rotate_tuple (fun i => psi (realVertices q) s z i / s),
    ← rotate_tuple (psi (realVertices q) s z)]
  simp_rw [psi_shift _ s z hr hs hz]
  exact h
end Strengthening
