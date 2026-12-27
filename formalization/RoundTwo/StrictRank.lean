import RoundTwo.LossRank
import RoundTwo.StrictLocal

/-! # Strict residual estimate in the presence of a parallel pair

At e=0 a single isolated square separates the denominator-square classes from
the full residual kernel. At positive e the original crossing budget suffices.
-/
noncomputable section
namespace RoundTwo.Strict
open MvPolynomial Jets Finset Rank Residual Loss
variable {n : ℕ} (P : CData n) {e k : ℕ} {G H : Form ℚ}

def denom (k : ℕ) : Submodule ℚ (S ℚ k) where
  carrier := {q | P.D ^ 2 ∣ q.val}
  zero_mem' := dvd_zero _
  add_mem' := fun ha hb => dvd_add ha hb
  smul_mem' := by
    intro a q h
    change P.D ^ 2 ∣ a • q.val
    rw [MvPolynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right h _

def classes (e : ℕ) (G H : Form ℚ) (k : ℕ) : Submodule ℚ (Q G H (P.m-e) k) :=
  (denom P k).map (relations G H (P.m-e) k).mkQ

theorem classes_le (e k : ℕ) (g : ∀ t, maps P e t G = 0) (h : ∀ t, maps P e t H = 0) :
    classes P e G H k ≤ LinearMap.ker (descended (maps P e) (P.m-e) k g h) := by
  rintro _ ⟨x,hx,rfl⟩
  exact crossing_class_mem_ker (selection P e) (charts P e) (full P e) g h (P.m-e) hx

theorem expression {q : S ℚ k}
    (h : (relations G H (P.m-e) k).mkQ q ∈ classes P e G H k) :
    ∃ R Y Z, q.val = P.D * R + (G * Y + H * Z) := by
  obtain ⟨x,hx,he⟩ := h
  have hm : q - x ∈ relations G H (P.m-e) k := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (relations G H (P.m-e) k).mkQ (q - x) = 0
    rw [map_sub,he,sub_self]
  obtain ⟨a,⟨y,hy⟩,b,⟨z,hz⟩,hab⟩ := Submodule.mem_sup.mp hm
  have hd : P.D ∣ x.val := dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) hx
  obtain ⟨R,hr⟩ := hd
  refine ⟨R,y.val,z.val,?_⟩
  rw [← hr,hy,hz]
  change q.val = x.val + (a+b).val
  rw [hab]
  change q.val = x.val + (q.val - x.val)
  abel

theorem choose_pair (hp : ∃ i j, i ≠ j ∧ P.Parallel i j) :
    ∃ t : ↥(selected P 0), P.Parallel ((selection P 0).i t) ((selection P 0).j t) := by
  classical
  obtain ⟨i,j,h,hp⟩ := hp
  have ht : ({i,j} : Finset (Fin n)) ∈ selected P 0 :=
    mem_filter.mpr ⟨by simp [pairs,h],.inl (by decide)⟩
  let t : ↥(selected P 0) := ⟨_,ht⟩
  refine ⟨t,?_⟩
  have hPar : Pairs.Parallel P.a ((selection P 0).pair t) := ⟨i,j,h,pair P 0 t,hp⟩
  obtain ⟨l,hl,he,hz⟩ := Pairs.other hPar ((selection P 0).i t) (by simp [Selection.pair])
  have hm : l ∈ (selection P 0).pair t := by rw [he]; simp
  simp only [Selection.pair, mem_insert, mem_singleton, hl.symm, false_or] at hm
  subst l
  exact hz

theorem four (hp : ∃ i j, i ≠ j ∧ P.Parallel i j) : 4 ≤ n := by
  obtain ⟨t,ht⟩ := choose_pair P hp
  have hc := parallel_mem P t ht
  have hm : t.val ∈ pairs n \ Pairs.sides P.σ :=
    mem_sdiff.mpr ⟨(mem_filter.mp t.property).1,fun h => side_finite P h hc⟩
  have h := card_pos.mpr ⟨_,hm⟩
  rw [(counts P).2.2] at h
  by_contra! hn
  rw [Nat.sub_eq_zero_of_le (show n ≤ 3 by omega),mul_zero] at h
  exact (lt_irrefl 0 h)

theorem local_combined {I : Type} [DecidableEq I] [Fintype I] {T : Type} {L : I → Form ℚ}
    (s : Selection I T) (c : ∀ t, Chart (L (s.i t)) (L (s.j t))) (b : T → Bool)
    (x : S ℚ k) (t : T) (u : ℕ)
    (hx : x.val = L (s.i t)^2 * (separator s L t * (c t).T ^ u)) :
    combined (atCrossings s c b) k x = 0 := by
  funext t'
  change atCrossings s c b t' x.val = 0
  rw [hx,atCrossings,localMap,AlgHom.comp_apply]
  by_cases he : t' = t
  · subst t'
    rw [map_mul,map_pow,Chart.jet_left,u_sq,zero_mul,map_zero]
  · rw [map_mul,map_mul (c t').jet,separator_zero s c he,zero_mul,mul_zero,map_zero]

theorem proper (r : Reduced P 0 G H) (hp : ∃ i j, i ≠ j ∧ P.Parallel i j)
    (hi : 2*n-2 ≤ k) (g : ∀ t, maps P 0 t G = 0) (h : ∀ t, maps P 0 t H = 0) :
    classes P 0 G H k < LinearMap.ker (descended (maps P 0) (P.m-0) k g h) := by
  refine lt_of_le_not_ge (classes_le P 0 k g h) ?_
  intro hin
  obtain ⟨t,ht⟩ := choose_pair P hp
  let s := selection P 0
  let c := charts P 0
  let u := k-(2*n-2)
  let W := separator s P.L t * (c t).T ^ u
  have hw : eval (c t).point W ≠ 0 := by
    have hm := separator_unit s c (noTriple P) t
    rw [unit_iff,Chart.residue_jet] at hm
    unfold W
    rw [map_mul,map_pow,Chart.point_third,one_pow,mul_one]
    exact hm
  have hq : (P.L (s.i t) ^ 2 * W).IsHomogeneous k := by
    have hh := ((linear P (s.i t)).pow 2).mul
      ((separator_degree s (linear P) t).mul ((c t).hT.pow u))
    rw [Fintype.card_fin,show 1*2+(2*(n-2)+1*u)=k by unfold u; have := P.hn; omega] at hh
    exact hh
  let q : S ℚ k := ⟨_,hq⟩
  have hzero : (relations G H (P.m-0) k).mkQ q ∈
      LinearMap.ker (descended (maps P 0) (P.m-0) k g h) := by
    rw [LinearMap.mem_ker,descended_mk]
    exact local_combined s c (full P 0) q t u rfl
  obtain ⟨R,Y,Z,he⟩ := expression P (hin hzero)
  have hG : P.F 0 = G := by simpa using r.left
  have hH : P.F 1 = H := by simpa using r.right
  rw [← hG,← hH] at he
  exact isolated_square P (s.ne t) ht (c t) hw R Y Z he

theorem positive (hp : ∃ i j, i ≠ j ∧ P.Parallel i j) (he : 0 < e) (hle : e ≤ 2) :
    (P.m-e)^2 < J P e + budget n := by
  have hn := four P hp
  have hm : P.m = 2*n-4 := rfl
  have hb := baseline P
  rw [← retained P e] at hb
  have ht := matching P
  rcases show e = 1 ∨ e = 2 by omega with rfl|rfl
  · have h : (P.m-1)^2 + (4*n-9) = P.m^2 := by
      rw [show 4*n-9 = 2*(P.m-1)+1 by omega,
        show P.m^2=(P.m-1+1)^2 by rw [Nat.sub_add_cancel (by omega : 1 ≤ P.m)]]
      ring
    norm_num [lost] at hb
    omega
  · have h : (P.m-2)^2 + (8*n-20) = P.m^2 := by
      rw [show 8*n-20 = 4*(P.m-2)+4 by omega,
        show P.m^2=(P.m-2+2)^2 by rw [Nat.sub_add_cancel (by omega : 2 ≤ P.m)]]
      ring
    norm_num [lost] at hb
    omega

theorem smaller (r : Reduced P e G H) (hp : ∃ i j, i ≠ j ∧ P.Parallel i j)
    (hk : 2*(P.m-e) ≤ k) (hi : 2*n-2 ≤ k) :
    Module.finrank ℚ (classes P e G H k) < budget n := by
  obtain ⟨g,h,_,_,he⟩ := estimate P r
  obtain ⟨_,_,hr,hb⟩ := he k hk hi
  by_cases hz : e = 0
  · subst e
    exact lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt (proper P r hp hi g h)) hb
  · have hlt := positive P hp (Nat.pos_of_ne_zero hz) r.le
    rw [← hr] at hlt
    exact lt_of_le_of_lt (Submodule.finrank_mono (classes_le P e k g h))
      (Nat.lt_of_add_lt_add_left hlt)

end RoundTwo.Strict
