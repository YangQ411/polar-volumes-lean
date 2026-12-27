import Wach.R14_SCORE

noncomputable section
namespace Wach.Table
variable {K : Type*} [Field K] [CharZero K]

def regularData (d : K) (u : Cells K) :=
  total u ≠ 0 ∧ Margins.good d (row u / total u) (col u / total u)

theorem margin_surj (r s : K) :
    ∃ u : Cells K, total u=1 ∧ row u/total u=r ∧ col u/total u=s := by
  have h : total (fill r s 0)=1 := by rw [sum4]; simp [fill]; ring
  exact ⟨_,h,by rw [h,div_one,(fill_margins ..).1],by rw [h,div_one,(fill_margins ..).2]⟩

theorem nonempty_regular {d : K} (hd : d ≠ 0) : ∃ u, regularData d u := by
  obtain ⟨u,h,r,s⟩ := margin_surj (1/2 : K) (1/2)
  refine ⟨u,by rw [h]; exact one_ne_zero,?_⟩
  rw [r,s]
  exact Margins.half d hd

theorem valid_iff {d r s t : K} (g : Margins.good d r s) :
    root d r s t ↔ Margins.eqn d r s t=0 := by
  refine ⟨And.left,fun e => ⟨e,?_⟩⟩
  obtain ⟨h0,h1,h3,h2⟩ := Margins.valid g e
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem classify {d : K} {u : Cells K} (g : regularData d u) (p : Cells K) :
    openPoint d p ∧ crit d u p ↔
      ∃ t, Margins.eqn d (row u/total u) (col u/total u) t=0 ∧
      fill (row u/total u) (col u/total u) t=p := by
  let e := rootsEquiv d u g.1
  constructor
  · intro hp
    let z := e.symm ⟨p,hp⟩
    exact ⟨z,z.property.1,congrArg Subtype.val (e.apply_symm_apply ⟨p,hp⟩)⟩
  · rintro ⟨t,ht,rfl⟩
    exact (e ⟨t,(valid_iff g.2).mpr ht⟩).property

theorem degreeTwo [IsAlgClosed K] {d : K} {u : Cells K} (hd : d ≠ 1)
    (g : regularData d u) :
    ∃ p q, p ≠ q ∧ ∀ z, openPoint d z ∧ crit d u z ↔ z=p ∨ z=q := by
  obtain ⟨x,y,hxy,h⟩ := Margins.two hd g.2
  let f := fill (row u/total u) (col u/total u)
  refine ⟨f x,f y,fun he => hxy (congrFun he 0),fun z => ?_⟩
  rw [classify g]
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases (h t).mp ht with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨x,(h x).mpr (.inl rfl),rfl⟩
    · exact ⟨y,(h y).mpr (.inr rfl),rfl⟩

theorem degreeOne {u : Cells K} (g : regularData 1 u) (p : Cells K) :
    openPoint 1 p ∧ crit 1 u p ↔
      p = fill (row u/total u) (col u/total u) ((row u/total u)*(col u/total u)) := by
  rw [classify g]
  simp only [Margins.linear,exists_eq_left,eq_comm (a := p)]

end Wach.Table
