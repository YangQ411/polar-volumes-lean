import Wach.R14_CLASSIFICATION
import Wach.R13_WEIGHTS
import Mathlib.Tactic.ComputeDegree
import Mathlib.FieldTheory.Separable

noncomputable section
namespace Wach.Witness
open Table Polynomial
open scoped Classical

def W (K : Type*) [CommRing K] : Frame K 4 where
  v := ![(0,0),(1,0),(3,1),(1,2)]
  w := ![(2,-1),(0,1),(-1,2),(-1,-2)]
  c := ![0,0,1,5]
  sense := 1

section Ring
variable {R : Type*} [CommRing R]

theorem wk : (W R).k = ![2,1,4,5] := by
  funext i
  fin_cases i <;> norm_num [W,Frame.k,det]

theorem wslack (x y : R) : (W R).slack (x,y) = ![2*x-y,y,1-x+2*y,5-x-2*y] := by
  funext i
  fin_cases i <;> norm_num [W,Frame.slack,dot] <;> ring

theorem wD (x y : R) : (W R).D (x,y) = (2*x-y)*y*(1-x+2*y)*(5-x-2*y) := by
  simp [Frame.D,Fin.prod_univ_four,wslack]

theorem wAi (x y : R) : (W R).Ai (x,y) =
    ![2*(1-x+2*y)*(5-x-2*y),(5-x-2*y)*(2*x-y),4*(2*x-y)*y,5*y*(1-x+2*y)] := by
  funext i
  have e : others i = {i+2,i+3} := by fin_cases i <;> decide
  have n : i+2 ≠ i+3 := by fin_cases i <;> decide
  simp [Frame.Ai,e,wk,wslack,n]
  fin_cases i <;> norm_num <;> ring

theorem wA (x y : R) : (W R).A (x,y) = 2*(5-x+8*y) := by
  simp [Frame.A,Fin.sum_univ_four,wAi]
  ring

theorem wInc : (W R).Incident := by
  intro i
  fin_cases i <;> norm_num [Frame.slack,W,dot]

theorem wMap {S : Type*} [CommRing S] (φ : R →+* S) : (W R).map φ = W S := by
  unfold Frame.map
  congr 1
  all_goals first | (funext i; fin_cases i <;> simp [W]) | simp [W]
  all_goals first | exact map_natCast φ 2 | exact map_natCast φ 3 | exact map_natCast φ 5

theorem wGenuine [LinearOrder R] [IsStrictOrderedRing R] : (W R).Genuine := by
  refine ⟨by decide,Or.inl rfl,wInc,?_,?_⟩
  · intro i j a b
    fin_cases i <;> fin_cases j <;> norm_num [Frame.slack,W,dot] at *
  · intro i
    rw [wk]
    fin_cases i <;> norm_num

end Ring

variable {K : Type*} [Field K] [CharZero K]

theorem wk_ne (i : Fin 4) : (W K).k i ≠ 0 := by
  rw [wk]
  fin_cases i <;> norm_num

theorem ratio : (W K).ratio = 8/5 := by norm_num [Frame.ratio,wk]

theorem generic [IsAlgClosed K] :
    (W K).dataTest (fun _ => 1) ≠ 0 ∧
    ∀ u, (W K).dataTest u ≠ 0 →
      {p | openPoint (W K).ratio p ∧ crit (W K).ratio u p}.encard = 2 ∧
      {x | (W K).paramCrit u x}.encard = 2 := by
  have h := R14_CLASSIFICATION (W ℚ) wGenuine (algebraMap ℚ K)
  have hf : (W ℚ).forecast = 2 := by norm_num [Frame.forecast,Frame.hasParallel,W,det]
  simpa only [wMap,hf,Nat.cast_ofNat] using h

open TrivSqZeroExt

omit [CharZero K] in
theorem wdA (x y a b : K) : (W K).dA (x,y) (a,b) = 2*(-a+8*b) := by
  rw [Frame.dA,Frame.dual,wMap]
  rw [show (W (DualNumber K)).A (jet (x,y) (a,b)) = _ from
    wA ((jet (x,y) (a,b)).1) ((jet (x,y) (a,b)).2)]
  rw [show (2 : DualNumber K) = inl (2:K) from (inl_natCast 2).symm,
    show (5 : DualNumber K) = inl (5:K) from (inl_natCast 5).symm,
    show (8 : DualNumber K) = inl (8:K) from (inl_natCast 8).symm]
  simp only [DualNumber.snd_mul,snd_add,snd_sub,snd_inl,fst_inl,zero_mul,add_zero]
  change 2 * ((0-a)+8*b) = _
  ring

omit [CharZero K] in
theorem wOmit (x y : K) : (W K).omitD (x,y) =
   ![y*(1-x+2*y)*(5-x-2*y),(2*x-y)*(1-x+2*y)*(5-x-2*y),
     (2*x-y)*y*(5-x-2*y),(2*x-y)*y*(1-x+2*y)] := by
  funext i
  have he : Finset.univ.erase i = ({i+1,i+2,i+3} : Finset (Fin 4)) := by
    fin_cases i <;> decide
  rw [Frame.omitD,he,wslack]
  fin_cases i <;> norm_num <;> ring

def clearedCrit (w : K × Cells K) (z : Pt K) : Prop :=
  (W K).Valid z ∧ ∀ d, (W K).cleared w z d = 0

def Solution (s : Set (Pt K)) (f : K[X]) (Y : K → K) (d : ℕ) : Prop :=
  f.natDegree = d ∧ Squarefree f ∧
  (∀ x y, (x,y) ∈ s ↔ f.eval x = 0 ∧ y = Y x) ∧
  {x | f.eval x = 0}.encard = d ∧ s.encard = d

theorem certify [IsAlgClosed K] (s : Set (Pt K)) (f : K[X]) (Y : K → K) (d : ℕ)
    (hd : f.natDegree = d)
    (hb : ∀ x : K, ∃ a b : K, a*f.eval x + b*f.derivative.eval x = 1)
    (h : ∀ x y, (x,y) ∈ s ↔ f.eval x = 0 ∧ y = Y x) :
    Solution s f Y d := by
  have sep : f.Separable := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
    intro x
    rw [coe_aeval_eq_eval]
    by_contra! he
    obtain ⟨a,b,H⟩ := hb x
    simp [he.1,he.2] at H
  have he : {x | f.eval x=0} = (↑f.roots.toFinset : Set K) := by
    ext x
    simp [mem_roots sep.ne_zero,IsRoot]
  have hc : {x | f.eval x=0}.encard = d := by
    rw [he, Set.encard_coe_eq_coe_finsetCard,Multiset.toFinset_card_of_nodup (nodup_roots sep),
      IsAlgClosed.card_roots_eq_natDegree,hd]
  refine ⟨hd,sep.squarefree,h,hc,?_⟩
  let g (x : K) := (x,Y x)
  have e : s = g '' {x | f.eval x = 0} := by
    ext ⟨x,y⟩
    simp only [Set.mem_image,Set.mem_ofPred_eq,h]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨x,a,rfl⟩
    · rintro ⟨x,a,e⟩
      cases e
      exact ⟨a,rfl⟩
  have hi : Function.Injective g := fun _ _ hxy => congrArg Prod.fst hxy
  rw [e,hi.encard_image,hc]

theorem scoreSubset (u : Cells K) :
    {z | (W K).paramCrit u z} ⊆ {z | clearedCrit (dataWeights u) z} := by
  let P := W K
  rintro z ⟨hz,hc⟩
  refine ⟨hz,fun d => ?_⟩
  have h : ∀ i, P.dp z d i / P.prob z i =
      (total (P.dg z d) - P.dg z d i - P.dg z d (i+1)) - P.dA z d / P.A z := by
    intro i
    have ha := hz.2
    have hi := P.Ai_ne wk_ne hz i
    rw [← P.dlog_Ai (by decide) wk_ne z d hz i]
    rw [Frame.dp,normalizedDot,quotientDot,Frame.prob,← P.dA_sum]
    change ((P.dAi z d i * P.A z - P.Ai z i * P.dA z d) / P.A z ^ 2) /
      (P.Ai z i / P.A z) = _
    change P.A z ≠ 0 at ha
    field_simp
  have ht : tangent P.ratio (P.prob z) (P.dp z d) := by
    rw [logTangent (P.containment wk_ne hz)]
    simp only [h]
    norm_num
    ring
  have e := hc (P.dp z d) ht
  change homogeneousScore u (P.prob z) (P.dp z d) = 0 at e
  have he : total (P.dp z d) = 0 := normalizedDot_sum _ _
  rw [homogeneousScore,he,zero_div,mul_zero,sub_zero,P.pullback (by decide) wk_ne u z d hz] at e
  change P.cleared _ _ _ = _
  rw [P.clear_log _ _ _ hz,e,mul_zero]

def DataSolution (u : Cells K) (f : K[X]) (Y : K → K) : Prop :=
  (W K).dataTest u ≠ 0 ∧
  {p | openPoint (W K).ratio p ∧ crit (W K).ratio u p}.encard = 2 ∧
  {z | (W K).paramCrit u z} = {z | clearedCrit (dataWeights u) z} ∧
  Solution {z | (W K).paramCrit u z} f Y 2

theorem scoreLift [IsAlgClosed K] (u : Cells K) (f : K[X]) (Y : K → K)
    (hu : (W K).dataTest u ≠ 0)
    (h : Solution {z | clearedCrit (dataWeights u) z} f Y 2) : DataSolution u f Y := by
  obtain ⟨hm,hp⟩ := generic.2 u hu
  have hc := h.2.2.2.2
  have hi := (Set.finite_of_encard_eq_coe hc).eq_of_subset_of_encard_le' (scoreSubset u)
    (by rw [hp,hc]; norm_num)
  exact ⟨hu,hm,hi,hi.symm ▸ h⟩

def polarCrit (z : Pt K) : Prop :=
  (W K).Valid z ∧ ∀ d, quotientDot ((1/2 : K) * (W K).A z) ((W K).D z)
      ((1/2 : K)*(W K).dA z d) ((W K).dD z d) /
        ((1/2 : K)*(W K).A z / (W K).D z) = 0

theorem polarLift : {z : Pt K | polarCrit z} = {z | clearedCrit (1,fun _ => 1) z} := by
  ext z
  simp only [Set.mem_ofPred_eq,polarCrit,clearedCrit]
  refine and_congr_right fun h => forall_congr' fun d => ?_
  rw [(W K).polar_score z d h _ (by norm_num), (W K).clear_log _ z d h]
  simp [((W K).valid_iff z).mp h]

theorem solve [IsAlgClosed K] (w : K × Cells K) (f : K[X]) (Y : K → K) (d : ℕ)
    (g h : K → K → K) (hd : f.natDegree = d)
    (hb : ∀ x : K, ∃ a b : K, a*f.eval x + b*f.derivative.eval x = 1)
    (eq : ∀ x y a b, (W K).cleared w (x,y) (a,b) = 2*(a*g x y+b*h x y))
    (fw : ∀ x y, (W K).Valid (x,y) → g x y=0 → h x y=0 → f.eval x=0 ∧ y=Y x)
    (rv : ∀ x, f.eval x=0 → (W K).Valid (x,Y x) ∧ g x (Y x)=0 ∧ h x (Y x)=0) :
    Solution {z | clearedCrit w z} f Y d := by
  refine certify _ _ _ _ hd hb fun x y => ?_
  constructor
  · rintro ⟨hv,he⟩
    refine fw _ _ hv ?_ ?_
    · simpa [eq] using he (1,0)
    · simpa [eq] using he (0,1)
  · rintro ⟨hf,rfl⟩
    obtain ⟨hv,hg,hh⟩ := rv x hf
    refine ⟨hv,?_⟩
    rintro ⟨a,b⟩
    rw [eq,hg,hh]
    ring

end Wach.Witness