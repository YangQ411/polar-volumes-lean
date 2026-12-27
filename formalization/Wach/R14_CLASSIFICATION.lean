import Wach.R14_PARALLEL
import Mathlib.Data.Set.Card
noncomputable section
namespace Wach
open Table
open scoped Classical
namespace Frame
variable {K : Type*} [Field K] (P : Frame K 4)

def forecast : ℕ := if P.hasParallel then 1 else 2

theorem allPairs (hk : ∀ i, P.k i ≠ 0) :
    P.hasParallel ↔ ∃ i j, i ≠ j ∧ det (P.w i) (P.w j)=0 := by
  constructor
  · rintro (h|h)
    · exact ⟨0,2,by decide,h⟩
    · exact ⟨1,3,by decide,h⟩
  · rintro ⟨i,j,hij,e⟩
    have a (l : Fin 4) : det (P.w l) (P.w (l+1)) ≠ 0 := by
      intro h
      apply hk l
      rw [k,h,mul_zero]
    have b : det (P.w j) (P.w i)=0 := by unfold det at e ⊢; linear_combination -e
    have c : j ≠ i+1 := fun h => a i (h ▸ e)
    have d : i ≠ j+1 := fun h => a j (h ▸ b)
    unfold hasParallel
    fin_cases i <;> fin_cases j <;> first
      | exact Or.inl e
      | exact Or.inl b
      | exact Or.inr e
      | exact Or.inr b
      | exact False.elim (hij rfl)
      | exact False.elim (c rfl)
      | exact False.elim (d rfl)

theorem forecastTransport (Q : Frame K 4) (hp : ∀ i, P.k i ≠ 0) (hq : ∀ i, Q.k i ≠ 0)
    (f : Equiv.Perm (Fin 4)) (r : Fin 4 → K) (hr : ∀ i, r i ≠ 0)
    (a b c d : K) (hd : a*d-b*c ≠ 0)
    (hw : ∀ i, Q.w i = (r i*(a*(P.w (f i)).1+b*(P.w (f i)).2),
        r i*(c*(P.w (f i)).1+d*(P.w (f i)).2))) : Q.forecast=P.forecast := by
  have e (i j) : det (Q.w i) (Q.w j)=0 ↔ det (P.w (f i)) (P.w (f j))=0 := by
    have eq : det (Q.w i) (Q.w j) =
        r i*r j*(a*d-b*c)*det (P.w (f i)) (P.w (f j)) := by
      rw [hw,hw]
      unfold det
      dsimp
      ring
    rw [eq,mul_eq_zero]
    simp [hd,hr]
  have eq : Q.hasParallel ↔ P.hasParallel := by
    rw [Q.allPairs hq,P.allPairs hp]
    constructor
    · rintro ⟨i,j,h,g⟩
      exact ⟨_,_,f.injective.ne h,(e i j).mp g⟩
    · rintro ⟨i,j,h,g⟩
      exact ⟨_,_,f.symm.injective.ne h,(e _ _).mpr (by simpa using g)⟩
  simp only [forecast,eq]
end Frame

theorem R14_CLASSIFICATION {F K : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field K] [CharZero K] [IsAlgClosed K] (Q : Frame F 4) (h : Q.Genuine) (φ : F →+* K) :
    let P := Q.map φ
    P.dataTest (fun _ => 1) ≠ 0 ∧
    ∀ u, P.dataTest u ≠ 0 →
      {p | openPoint P.ratio p ∧ crit P.ratio u p}.encard = Q.forecast ∧
      {x | P.paramCrit u x}.encard = Q.forecast := by
  intro P
  refine ⟨Q.witness φ h,fun u hu => ?_⟩
  have hi := Q.map_incident φ h.incident
  have hk := Q.hkMap φ h
  have hs : P.sense ≠ 0 := by
    intro e
    apply hk 0
    change P.sense * _ = 0
    rw [e,zero_mul]
  have he : P.hasParallel ↔ Q.hasParallel := by
    have m (i j) : det (P.w i) (P.w j) = φ (det (Q.w i) (Q.w j)) := by
      simp [det,P,Frame.map]
    simp only [Frame.hasParallel,m,map_eq_zero_iff φ φ.injective]
  obtain ⟨ep,one⟩ := R14_PARALLEL P hi hk hs
  unfold Frame.forecast
  split
  next e =>
    obtain ⟨hm,hx⟩ := one (he.mpr e) u hu
    simp_rw [hm,hx]
    simp
  next e =>
    obtain ⟨p,q,ne,nb,hm,hx⟩ := R14_DEGREE_TWO P hi hk
      (fun g => e (he.mp (ep.mp g))) u hu
    have m : {z | openPoint P.ratio z ∧ crit P.ratio u z} = {p,q} := by
      ext z; exact hm z
    have b : {x | P.paramCrit u x} = {P.bary p,P.bary q} := by
      ext z; exact hx z
    rw [m,b,Set.encard_pair ne,Set.encard_pair nb]
    norm_num

end Wach
