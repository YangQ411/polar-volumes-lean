import QChart

noncomputable section
namespace P2Q
open PolarVolumes PolarVolumes.Analytic PolarVolumes.Toric PolarVolumes.Plus.Quadratic
open Set

abbrev Mid : Set X := (patch 1).source
abbrev Last : Set X := (patch 2).source

theorem sourceFace (i : Fin 4) (x : X) :
    x ∈ (patch i).source ↔ face x ⊆ {i,nextIndex i} := by
  let P := patch i
  refine ⟨P.face_subset x, fun h hx => ?_⟩
  obtain ⟨k,hk,hpos⟩ := (Patch.vanishes_iff covered x P.w).mp hx
  change 0 < ev (ray k) (cross (ray P.i) (ray P.j)) at hpos
  have he : k = P.i ∨ k = P.j := h hk
  rcases he with h₁ | h₂
  · rw [h₁,ev_left] at hpos
    exact lt_irrefl _ hpos
  · rw [h₂,ev_right] at hpos
    exact lt_irrefl _ hpos

theorem coverAll : A ∪ B ∪ Mid ∪ Last = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨i,hi⟩ := Patch.cover_by nextIndex patch (fun _ => rfl) (fun _ => rfl) all_faces x
  fin_cases i
  · exact Or.inl (Or.inl (Or.inr hi))
  · exact Or.inl (Or.inr hi)
  · exact Or.inr hi
  · exact Or.inl (Or.inl (Or.inl hi))

def midCoord : Mid ≃ₜ ℂ × ℂ × Cstar := (patch 1).chart.toHomeomorphSourceTarget.trans cyl
def lastCoord : Last ≃ₜ ℂ × ℂ × Cstar := (patch 2).chart.toHomeomorphSourceTarget.trans cyl

theorem midMeet (x : Mid) : x.val ∈ A ∪ B ↔ (midCoord x).2.1 ≠ 0 := by
  have hf : face x.val ⊆ {1,2} := (sourceFace 1 x.val).mp x.property
  have hj : 2 ∈ face x.val ↔ (midCoord x).2.1 = 0 := (patch 1).face_j _ x.property
  rw [Ne, ← hj]
  constructor
  · rintro (h|h) h2
    · exact (by decide : (2 : Fin 4) ∉ ({3,0} : Set (Fin 4))) ((sourceFace 3 _).mp h h2)
    · exact (by decide : (2 : Fin 4) ∉ ({0,1} : Set (Fin 4))) ((sourceFace 0 _).mp h h2)
  · intro hn
    right
    apply (sourceFace 0 _).mpr
    intro i hi
    rcases (show i = 1 ∨ i = 2 from hf hi) with h|h
    · exact Or.inr h
    · exact (hn (h ▸ hi)).elim

theorem lastMeet (x : Last) :
    x.val ∈ A ∪ B ∪ Mid ↔ ((lastCoord x).1,(lastCoord x).2.1) ≠ (0 : ℂ × ℂ) := by
  have hf : face x.val ⊆ {2,3} := (sourceFace 2 x.val).mp x.property
  have hi : 2 ∈ face x.val ↔ (lastCoord x).1 = 0 := (patch 2).face_i _ x.property
  have hj : 3 ∈ face x.val ↔ (lastCoord x).2.1 = 0 := (patch 2).face_j _ x.property
  constructor
  · intro h e
    have h2 := hi.mpr (congrArg Prod.fst e)
    have h3 := hj.mpr (congrArg Prod.snd e)
    rcases h with (h|h)|h
    · exact (by decide : (2 : Fin 4) ∉ ({3,0} : Set (Fin 4))) ((sourceFace 3 _).mp h h2)
    · exact (by decide : (2 : Fin 4) ∉ ({0,1} : Set (Fin 4))) ((sourceFace 0 _).mp h h2)
    · exact (by decide : (3 : Fin 4) ∉ ({1,2} : Set (Fin 4))) ((sourceFace 1 _).mp h h3)
  · intro hn
    by_cases h : 2 ∈ face x.val
    · right
      apply (sourceFace 1 _).mpr
      intro i hx
      rcases (show i = 2 ∨ i = 3 from hf hx) with e|e
      · exact Or.inr e
      · exact (hn (Prod.ext (hi.mp h) (hj.mp (e ▸ hx)))).elim
    · left; left
      apply (sourceFace 3 _).mpr
      intro i hx
      rcases (show i = 2 ∨ i = 3 from hf hx) with e|e
      · exact (h (e ▸ hx)).elim
      · exact Or.inl e

def splitInter (S T : Set X) : (S ∩ T : Set X) ≃ₜ {x : S // x.val ∈ T} where
  toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  invFun x := ⟨x.val.val,x.val.property,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def midModel : {p : ℂ × ℂ × Cstar // p.2.1 ≠ 0} ≃ₜ ℂ × Cstar × Cstar where
  toFun p := (p.val.1,⟨p.val.2.1,p.property⟩,p.val.2.2)
  invFun p := ⟨(p.1,p.2.1.val,p.2.2),p.2.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def lastModel : {p : ℂ × ℂ × Cstar // (p.1,p.2.1) ≠ (0 : ℂ × ℂ)} ≃ₜ
    {p : ℂ × ℂ // p ≠ 0} × Cstar where
  toFun p := (⟨(p.val.1,p.val.2.1),p.property⟩,p.val.2.2)
  invFun p := ⟨(p.1.val.1,p.1.val.2,p.2),p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def midOverlap : (Mid ∩ (A ∪ B) : Set X) ≃ₜ ℂ × Cstar × Cstar :=
  ((splitInter Mid (A ∪ B)).trans (midCoord.subtype (q := fun p => p.2.1 ≠ 0) midMeet)).trans midModel

def lastOverlap : (Last ∩ (A ∪ B ∪ Mid) : Set X) ≃ₜ {p : ℂ × ℂ // p ≠ 0} × Cstar :=
  ((splitInter Last (A ∪ B ∪ Mid)).trans
    (lastCoord.subtype (q := fun p => (p.1,p.2.1) ≠ (0 : ℂ × ℂ)) lastMeet)).trans lastModel

theorem midProjection (x : (Mid ∩ (A ∪ B) : Set X)) :
    (midCoord ⟨x.val,x.property.1⟩).2.2 = (midOverlap x).2.2 := rfl

theorem lastProjection (x : (Last ∩ (A ∪ B ∪ Mid) : Set X)) :
    (lastCoord ⟨x.val,x.property.1⟩).2.2 = (lastOverlap x).2 := rfl

theorem midFactor : Mid ∩ (A ∪ B) ⊆ B := by
  rintro x ⟨hx,hm⟩
  have h := (midMeet ⟨x,hx⟩).mp hm
  have h2 : 2 ∉ face x := fun e => h (((patch 1).face_j _ hx).mp e)
  apply (sourceFace 0 _).mpr
  intro i hi
  rcases (show i = 1 ∨ i = 2 from (sourceFace 1 _).mp hx hi) with e|e
  · exact Or.inr e
  · exact (h2 (e ▸ hi)).elim

theorem midPaths : PathConnectedSpace (Mid ∩ (A ∪ B) : Set X) := by
  let _ := starPath
  exact midOverlap.symm.pathConnectedSpace

#check Mid
#print axioms Mid
#check Last
#print axioms Last
#check sourceFace
#print axioms sourceFace
#check coverAll
#print axioms coverAll
#check midCoord
#print axioms midCoord
#check lastCoord
#print axioms lastCoord
#check midMeet
#print axioms midMeet
#check lastMeet
#print axioms lastMeet
#check splitInter
#print axioms splitInter
#check midModel
#print axioms midModel
#check lastModel
#print axioms lastModel
#check midOverlap
#print axioms midOverlap
#check lastOverlap
#print axioms lastOverlap
#check midProjection
#print axioms midProjection
#check lastProjection
#print axioms lastProjection
#check midFactor
#print axioms midFactor
#check midPaths
#print axioms midPaths
end P2Q
