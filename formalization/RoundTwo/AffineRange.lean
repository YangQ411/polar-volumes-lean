import RoundTwo.AffineSaturation

/-! # Stable graded pieces exhaust the affine quotient -/

noncomputable section
namespace RoundTwo.Affine
open MvPolynomial Cyclic Rank
variable {K : Type} [Field K] {d k : ℕ}
local notation "T" => MvPolynomial (Fin 3) K
local notation "B" => MvPolynomial (Fin 2) K

abbrev chartIdeal (G H : T) : Ideal B := Ideal.span {Zchart G,Zchart H}

def toAffine (G H : T) (k : ℕ) : S K k →ₗ[K] (B ⧸ chartIdeal G H) where
  toFun x := Ideal.Quotient.mkₐ K _ (Zchart x.val)
  map_add' x y := by simp
  map_smul' a y := by
    change Ideal.Quotient.mkₐ K _ (Zchart (a • y.val)) = a • Ideal.Quotient.mkₐ K _ (Zchart y.val)
    rw [smul_eq_C_mul,map_mul,show Zchart (C a : T) = C a by simp [Zchart],
      ← smul_eq_C_mul,map_smul]

variable {G H : MvPolynomial (Fin 3) K}

theorem toAffine_ker (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d)
    (hc : IsRelPrime (leading G) (leading H)) (hn : leading G ≠ 0) (hk : d ≤ k) :
    (toAffine G H k).ker = relations G H d k := by
  ext x
  rw [LinearMap.mem_ker]
  change Ideal.Quotient.mk (chartIdeal G H) (Zchart x.val) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp (homogenize hg hh hc hn x.property h)
    let y : S K (k-d) := ⟨_,homogeneousComponent_isHomogeneous (k-d) a⟩
    let z : S K (k-d) := ⟨_,homogeneousComponent_isHomogeneous (k-d) b⟩
    refine Submodule.mem_sup.mpr ⟨mulMap hg hk y, ⟨y,rfl⟩,mulMap hh hk z,⟨z,rfl⟩,?_⟩
    have e := congrArg (homogeneousComponent (d+(k-d))) he
    rw [map_add,mul_comm a G,mul_comm b H,component_mul hg,component_mul hh,
      Nat.add_sub_of_le hk,homogeneousComponent_eq_self x.property] at e
    exact Subtype.ext e
  · intro h
    obtain ⟨y,⟨a,ha⟩,z,⟨b,hb⟩,rfl⟩ := Submodule.mem_sup.mp h
    change Zchart (y.val + z.val) ∈ _
    rw [← ha,← hb,map_add,map_mul,map_mul]
    exact Ideal.mem_span_pair.mpr ⟨Zchart a.val,Zchart b.val,by rw [mul_comm _ (Zchart G),mul_comm _ (Zchart H)]⟩

theorem toAffine_rank (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d) (hd : 0 < d)
    (hc : IsRelPrime (leading G) (leading H)) (hn : leading G ≠ 0)
    (hg0 : G ≠ 0) (hh0 : H ≠ 0) (hcop : IsRelPrime G H) (hk : 2*d ≤ k) :
    Module.finrank K (LinearMap.range (toAffine G H k)) = d^2 := by
  rw [← (toAffine G H k).quotKerEquivRange.finrank_eq,
    toAffine_ker hg hh hc hn (by omega)]
  exact finrank_Q hg hh hg0 hh0 hcop hd hk

theorem toAffine_mono (G H : T) {s t : ℕ} (hst : s ≤ t) :
    LinearMap.range (toAffine G H s) ≤ LinearMap.range (toAffine G H t) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨h,e⟩ := pad x.property hst
  exact ⟨⟨_,h⟩,congrArg (Ideal.Quotient.mk (chartIdeal G H)) e⟩

theorem toAffine_surjective (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d) (hd : 0 < d)
    (hc : IsRelPrime (leading G) (leading H)) (hn : leading G ≠ 0)
    (hg0 : G ≠ 0) (hh0 : H ≠ 0) (hcop : IsRelPrime G H) (hk : 2*d ≤ k) :
    Function.Surjective (toAffine G H k) := by
  intro x
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨s,p,hp,rfl⟩ := lift_binary q
  have hm := toAffine_mono G H (le_max_left k s)
  have eq := Submodule.eq_of_le_of_finrank_le hm (by
    rw [toAffine_rank hg hh hd hc hn hg0 hh0 hcop hk,
      toAffine_rank hg hh hd hc hn hg0 hh0 hcop (hk.trans (le_max_left _ _))])
  change Ideal.Quotient.mk (chartIdeal G H) (Zchart p) ∈ LinearMap.range (toAffine G H k)
  rw [eq]
  exact toAffine_mono G H (le_max_right k s) ⟨⟨p,hp⟩,rfl⟩

end RoundTwo.Affine
