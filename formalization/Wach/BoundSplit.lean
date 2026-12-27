import Wach.BoundCRT
import Wach.BoundLength

noncomputable section
namespace Wach.Frame
open MvPolynomial Length Wach.Bound

variable {K : Type} [Field K] [CharZero K] (P : Frame K 4)
abbrev validAlg (w : Residues K) := CRT.Away (P.eqIdeal w) P.removePoly

def splitMap (w : Residues K) :=
  CRT.mapAll (P.eqIdeal w) P.removePoly (P.badIdeal w) (fun _ => le_J _ _)

omit [CharZero K] in
theorem saturated (w : Residues K) (p : Plane K) :
    algebraMap (Plane K ⧸ P.eqIdeal w) (P.validAlg w) (Ideal.Quotient.mk _ p) = 0 ↔
    ∃ n : ℕ, P.removePoly^n * p ∈ P.eqIdeal w := by
  rw [IsLocalization.map_eq_zero_iff (.powers (Ideal.Quotient.mk (P.eqIdeal w) P.removePoly))]
  constructor
  · rintro ⟨⟨_,n,rfl⟩,hn⟩
    refine ⟨n,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_mul,map_pow]
    exact hn
  · rintro ⟨n,hn⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul,map_pow] at hn
    exact ⟨⟨_,n,rfl⟩,hn⟩

theorem common_bad (h : P.Proper) (t : P.transverseRows) {w : Residues K}
    (a : active w) (x : Fin 2 → K) :
    (∀ f ∈ P.eqIdeal w, aeval x f = 0) ∧ aeval x P.removePoly = 0 ↔
    ∃ i, vec (P.invalidPoint i) = x := by
  rw [P.eval_remove h]
  have e : vec (x 0,x 1) = x := by funext i; fin_cases i <;> rfl
  have b : (∃ i, vec (P.invalidPoint i) = x) ↔ ∃ i, P.invalidPoint i = (x 0,x 1) :=
    exists_congr fun _ => ⟨fun u => vec_inj (u.trans e.symm),fun u => (congrArg vec u).trans e⟩
  rw [b,← P.invalid_support h t a,P.valid_iff,ne_eq,not_not]
  constructor
  · rintro ⟨f,g⟩
    have ex := f _ (Ideal.subset_span (Set.mem_insert (P.affQuartic w (1,0)) _))
    have ey := f _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [P.eval_affQuartic h,div_eq_zero_iff] at ex ey
    have hx := ex.resolve_right (by norm_num)
    have hy := ey.resolve_right (by norm_num)
    refine ⟨g,fun d => ?_⟩
    rw [← P.eqForm_affine h,P.eqForm_coord,P.eqForm_affine h,P.eqForm_affine h,hx,hy]
    ring
  · rintro ⟨g,f⟩
    refine ⟨?_,g⟩
    intro p hp
    obtain ⟨u,v,rfl⟩ := Ideal.mem_span_pair.mp hp
    rw [map_add,map_mul,map_mul,P.eval_affQuartic h,P.eval_affQuartic h,f,f]
    simp

variable [IsAlgClosed K]
theorem split_bijective (h : P.Proper) (t : P.transverseRows) {w : Residues K}
    (a : active w) : Function.Bijective (P.splitMap w) := by
  let _ := (P.total_length h t a).2.2.2.2.1
  obtain ⟨n,r,hr⟩ := stabilize (P.eqIdeal w) P.removePoly
  refine CRT.split _ _ _ _ ?_ n ?_ ?_
  · intro i j hij
    exact cop_J _ _ (fun e => hij (P.invalid_injective h t (vec_inj e)))
  · intro i
    have e := ((P.common_bad h t a (vec (P.invalidPoint i))).mpr ⟨i,rfl⟩).2
    apply (mem_J _ _ _).mpr
    exact ⟨1-P.removePoly*r,by rw [map_sub,map_one,map_mul,e,zero_mul,sub_zero]; exact one_ne_zero,hr⟩
  · intro x hx hs
    obtain ⟨i,rfl⟩ := (P.common_bad h t a x).mp ⟨hx,hs⟩
    exact ⟨i,fun p hp => (mem_J _ _ p).mp hp⟩

theorem rank_budget (h : P.Proper) (t : P.transverseRows) {w : Residues K}
    (a : active w) {m : ℕ} (l : P.allLocal w m) :
    Module.Finite K (P.validAlg w) ∧ 16 = 4 + 2*m + Module.finrank K (P.validAlg w) := by
  let _ := (P.total_length h t a).2.2.2.2.1
  have fin : ∀ i, Module.Finite K (Plane K ⧸ P.badIdeal w i) := fun i =>
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ K (show P.eqIdeal w ≤ P.badIdeal w i from
      le_J _ _)).toLinearMap (by
        intro z
        obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨Ideal.Quotient.mk _ p,rfl⟩)
  obtain ⟨f,e⟩ := CRT.length _ _ _ _ (P.split_bijective h t a)
  rw [(P.total_length h t a).2.2.2.2.2,P.bad_rank h t a l] at e
  exact ⟨f,e⟩
end Wach.Frame
