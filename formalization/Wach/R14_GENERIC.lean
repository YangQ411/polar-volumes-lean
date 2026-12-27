import Wach.Avoid

noncomputable section
namespace Wach
open Table
namespace Frame
variable {K : Type*} [Field K] [CharZero K] (P : Frame K 4)

def coeffDelta (u : Cells K) :=
  (total u+(P.ratio-1)*(row u+col u))^2+
     4*P.ratio*(1-P.ratio)*row u*col u

def dataTest (u : Cells K) :=
  total u * row u * col u * (total u-row u) * (total u-col u) *
    P.coeffDelta u * ∏ i, (P.evalPair u i + P.evalPair u (i+2))

theorem test_ok (hk : ∀ i, P.k i ≠ 0) {u : Cells K} (h : P.dataTest u ≠ 0) :
    regularData P.ratio u ∧ P.avoid u := by
  unfold dataTest at h
  simp only [ne_eq,mul_eq_zero,not_or,Finset.prod_eq_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨ht,hr⟩,hs⟩,hr'⟩,hs'⟩,hd⟩,ha⟩ := h
  refine ⟨⟨ht,P.ratio_ne hk,div_ne_zero hr ht,div_ne_zero hs ht,?_,?_,?_⟩,?_⟩
  · rw [← div_self ht,← sub_div]
    exact div_ne_zero hr' ht
  · rw [← div_self ht,← sub_div]
    exact div_ne_zero hs' ht
  · have e : Margins.delta P.ratio (row u/total u) (col u/total u) =
        P.coeffDelta u / total u^2 := by
      unfold Margins.delta Margins.lin discrim coeffDelta
      field_simp
      <;> ring
    rw [e]
    exact div_ne_zero hd (pow_ne_zero _ ht)
  · exact fun i e => ha ⟨i,Finset.mem_univ i,e⟩

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  (Q : Frame F 4) (φ : F →+* K)

theorem pair_pos (h : Q.Genuine) (i : Fin 4) : 0 < Q.evalPair (fun _ => 1) i := by
  have h1 : 0 < Q.slack (Q.v i) (i+3) :=
    h.strict _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have h2 : 0 < Q.slack (Q.v (i+1)) i :=
    h.strict _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have h3 : 0 < Q.slack (Q.v (i+2)) i :=
    h.strict _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  unfold evalPair coeff
  simp only [one_mul]
  exact mul_pos (mul_pos (h.turn _) h1) (add_pos h2 h3)

theorem mapPair (i : Fin 4) :
    (Q.map φ).evalPair (fun _ => 1) i = φ (Q.evalPair (fun _ => 1) i) := by
  have h (a b : Fin 4) :
      (Q.map φ).slack ((Q.map φ).v a) b = φ (Q.slack (Q.v a) b) :=
    Q.map_slack φ _ _
  simp [evalPair,coeff,h,map_k]

theorem hkMap (h : Q.Genuine) (i : Fin 4) : (Q.map φ).k i ≠ 0 := by
  rw [map_k]
  exact (map_ne_zero_iff φ φ.injective).mpr (h.turn i).ne'

theorem witness (h : Q.Genuine) : (Q.map φ).dataTest (fun _ => 1) ≠ 0 := by
  have hh := (Q.map φ).ratio_ne (Q.hkMap φ h)
  have hd : (Q.map φ).coeffDelta (fun _ => 1) = 16*(Q.map φ).ratio := by
    unfold coeffDelta
    rw [sum4]
    unfold row col
    ring
  have hp : ∀ i, (Q.map φ).evalPair (fun _ => 1) i +
      (Q.map φ).evalPair (fun _ => 1) (i+2) ≠ 0 := by
    intro i
    rw [mapPair,mapPair,← map_add]
    exact (map_ne_zero_iff φ φ.injective).mpr
      (add_pos (Q.pair_pos h i) (Q.pair_pos h (i+2))).ne'
  unfold dataTest
  rw [hd]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun i _ => hp i)
  rw [sum4]
  unfold row col
  norm_num [hh]
end Frame

namespace Table
variable {K : Type*} [Field K] [CharZero K]

theorem noKernel {d : K} {u p : Cells K} (h : regularData d u)
    (hp : openPoint d p) (hc : crit d u p) (v : Cells K) (hv : tangent d p v)
    (hs : total v=0) (hr : row v=0) (hk : col v=0) : v=0 := by
  obtain ⟨t,ht,rfl⟩ := (classify h p).mp ⟨hp,hc⟩
  have hn := Margins.simple h.2 ht
  rw [sum4] at hs
  unfold row at hr
  unfold col at hk
  have e1 : v 1 = -v 0 := by linear_combination hr
  have e2 : v 2 = v 0 := by linear_combination hs-hr-hk
  have e3 : v 3 = -v 0 := by linear_combination hk
  have e0 : v 0 = 0 := by
    apply (mul_eq_zero.mp (show (2*(1-d)*t+Margins.lin d (row u/total u) (col u/total u))*v 0=0 from ?_)).resolve_left hn
    simp [tangent,fill,e1,e2,e3] at hv
    unfold Margins.lin
    linear_combination hv
  funext i
  fin_cases i <;> simp [e0,e1,e2,e3]

end Table

theorem R14_GENERIC {F K : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field K] [CharZero K] (Q : Frame F 4) (h : Q.Genuine) (φ : F →+* K) :
    let P := Q.map φ
    P.dataTest (fun _ => 1) ≠ 0 ∧
    (∀ r s : K, ∃ u : Cells K, total u=1 ∧ row u/total u=r ∧ col u/total u=s) ∧
    ∀ u, P.dataTest u ≠ 0 → regularData P.ratio u ∧
    ∀ p, openPoint P.ratio p → crit P.ratio u p →
      (P.Valid (P.bary p) ∧ P.prob (P.bary p)=p) ∧
      ∀ v, tangent P.ratio p v → total v=0 → row v=0 → col v=0 → v=0 := by
  intro P
  refine ⟨Q.witness φ h,margin_surj,fun u hu => ?_⟩
  have hk := Q.hkMap φ h
  obtain ⟨g,a⟩ := P.test_ok hk hu
  exact ⟨g,fun _ hp hc => ⟨P.validRecovery (Q.map_incident φ h.incident) hk a hp hc,
    noKernel g hp hc⟩⟩

end Wach
