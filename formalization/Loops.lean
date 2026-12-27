import QChart
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

noncomputable section
namespace P2Loop
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 200000

variable {Y Z D T : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace D] [TopologicalSpace T]

/-- Equal last coordinates give a homotopy fixing both endpoints in a patch. -/
theorem sameLast (e : Y ≃ₜ ℂ × ℂ × T) {y : Y} (p q : Path y y)
    (h : ∀ s, (e (p s)).2.2 = (e (q s)).2.2) : p.Homotopic q := by
  exact ⟨{
    toFun := fun x => e.symm
      ((1 - x.1.val) • (e (p x.2)).1 + x.1.val • (e (q x.2)).1,
       (1 - x.1.val) • (e (p x.2)).2.1 + x.1.val • (e (q x.2)).2.1,
       (e (p x.2)).2.2)
    continuous_toFun := by fun_prop
    map_zero_left := by intro s; simp
    map_one_left := by intro s; simp [h s]
    prop' := by
      intro t s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> simp [← add_mul] }⟩

section
variable (e : Y ≃ₜ ℂ × ℂ × T) (d : Z ≃ₜ ℂ × ℂ × T) (u : D ≃ₜ ℂ × T × T)
    (f : C(D,Y)) (g : C(D,Z))
    (hf : ∀ x, (e (f x)).2.2 = (u x).2.1)
    (hg : ∀ x, (d (g x)).2.2 = (u x).2.2)
include hf hg

/-- Lift the two projected homotopies together, interpolating the remaining coordinate. -/
theorem liftHom {x : D} (p q : Path x x)
    (ha : (p.map f.continuous).Homotopic (q.map f.continuous))
    (hb : (p.map g.continuous).Homotopic (q.map g.continuous)) : p.Homotopic q := by
  obtain ⟨F⟩ := ha
  obtain ⟨G⟩ := hb
  exact ⟨{
    toFun := fun v => u.symm
      ((1 - v.1.val) • (u (p v.2)).1 + v.1.val • (u (q v.2)).1,
       (e (F v)).2.2, (d (G v)).2.2)
    continuous_toFun := by fun_prop
    map_zero_left := by intro s; simp [hf,hg]
    map_one_left := by intro s; simp [hf,hg]
    prop' := by
      intro t s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> simp [← add_mul,hf,hg] }⟩

/-- Build an overlap loop through the specified basepoint from arbitrary patch loops. -/
theorem liftPair {x : D} (p : Path (f x) (f x)) (q : Path (g x) (g x)) :
    ∃ r : Path x x, (r.map f.continuous).Homotopic p ∧ (r.map g.continuous).Homotopic q := by
  let r : Path x x := {
    toFun := fun s => u.symm ((u x).1,(e (p s)).2.2,(d (q s)).2.2)
    continuous_toFun := by fun_prop
    source' := by simp [hf,hg]
    target' := by simp [hf,hg] }
  refine ⟨r, sameLast e _ _ ?_, sameLast d _ _ ?_⟩
  · intro s
    change (e (f (u.symm _))).2.2 = _
    rw [hf, Homeomorph.apply_symm_apply]
  · intro s
    change (d (g (u.symm _))).2.2 = _
    rw [hg, Homeomorph.apply_symm_apply]
end

open Path.Homotopic.Quotient

theorem representative {x : D} (a : FundamentalGroup D x) :
    ∃ p : Path x x, FundamentalGroup.fromPath (mk p) = a := by
  obtain ⟨p,hp⟩ := mk_surjective (FundamentalGroup.toPath a)
  exact ⟨p, congrArg FundamentalGroup.fromPath hp⟩

theorem pairBijective (e : Y ≃ₜ ℂ × ℂ × T) (d : Z ≃ₜ ℂ × ℂ × T) (u : D ≃ₜ ℂ × T × T)
    (f : C(D,Y)) (g : C(D,Z))
    (hf : ∀ x, (e (f x)).2.2 = (u x).2.1)
    (hg : ∀ x, (d (g x)).2.2 = (u x).2.2) (x : D) :
    Function.Bijective ((FundamentalGroup.map f x).prod (FundamentalGroup.map g x)) := by
  constructor
  · intro a b h
    obtain ⟨p,rfl⟩ := representative a
    obtain ⟨q,rfl⟩ := representative b
    have ha : mk (p.map f.continuous) = mk (q.map f.continuous) :=
      congrArg FundamentalGroup.toPath (congrArg Prod.fst h)
    have hb : mk (p.map g.continuous) = mk (q.map g.continuous) :=
      congrArg FundamentalGroup.toPath (congrArg Prod.snd h)
    apply congrArg FundamentalGroup.fromPath
    exact Path.Homotopic.Quotient.eq.mpr
      (liftHom e d u f g hf hg p q (Path.Homotopic.Quotient.eq.mp ha)
        (Path.Homotopic.Quotient.eq.mp hb))
  · rintro ⟨a,b⟩
    obtain ⟨p,rfl⟩ := representative a
    obtain ⟨q,rfl⟩ := representative b
    obtain ⟨r,hr,hs⟩ := liftPair e d u f g hf hg p q
    refine ⟨FundamentalGroup.fromPath (mk r), Prod.ext ?_ ?_⟩
    · exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hr)
    · exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hs)

open P2Q

/-- The two actual overlap inclusions jointly induce an isomorphism on fundamental groups. -/
theorem bijective (x : I) :
    Function.Bijective ((FundamentalGroup.map incA x).prod (FundamentalGroup.map incB x)) :=
  pairBijective aCoord bCoord iCoord incA incB incA_proj incB_proj x

def piOneEquiv (x : I) :
    FundamentalGroup I x ≃* FundamentalGroup A (incA x) × FundamentalGroup B (incB x) :=
  MulEquiv.ofBijective _ (bijective x)

#check sameLast
#print axioms sameLast
#check liftHom
#print axioms liftHom
#check liftPair
#print axioms liftPair
#check representative
#print axioms representative
#check pairBijective
#print axioms pairBijective
#check bijective
#print axioms bijective
#check piOneEquiv
#print axioms piOneEquiv
end P2Loop
