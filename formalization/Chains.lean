import Maps
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial
noncomputable section
namespace P2Chains
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000

abbrev R := ModuleCat.of ℚ ℚ
abbrev K (X : SSet.{0}) := X.chainComplex R
variable {X : SSet.{0}}

def edge (a : X _⦋1⦌) : R ⟶ (K X).opcycles 1 :=
  X.ιChainComplex a ≫ (K X).pOpcycles 1

theorem tri (t : X _⦋2⦌) : edge (X.δ 1 t) = edge (X.δ 2 t) + edge (X.δ 0 t) := by
  have h : X.ιChainComplex t ≫ (K X).d 2 1 ≫ (K X).pOpcycles 1 = 0 := by simp
  rw [← Category.assoc, SSet.ιChainComplex_d] at h
  simp [Fin.sum_univ_succ, Preadditive.add_comp, Preadditive.neg_comp] at h
  unfold edge
  symm
  apply sub_eq_zero.mp
  rw [← h]
  abel

theorem bounds (f g : X ⟶ X)
    (b : X _⦋0⦌ → (R ⟶ (K X).opcycles 1))
    (hb : ∀ a : X _⦋1⦌, edge a = edge (f.app _ a) + edge (g.app _ a) +
        (b (X.δ 0 a) - b (X.δ 1 a))) :
    𝟙 ((K X).homology 1) = SSet.homologyMap f R 1 + SSet.homologyMap g R 1 := by
  let d : (K X).X 0 ⟶ (K X).opcycles 1 := Sigma.desc b
  have hd (x : X _⦋0⦌) : X.ιChainComplex x ≫ d = b x := by
    simp [d,SSet.ιChainComplex]
  have he : (K X).pOpcycles 1 =
      ((SSet.chainComplexMap f R).f 1 ≫ (K X).pOpcycles 1) +
      ((SSet.chainComplexMap g R).f 1 ≫ (K X).pOpcycles 1) +
      (K X).d 1 0 ≫ d := by
    apply SSet.chainComplex_hom_ext
    intro a
    rw [Preadditive.comp_add,Preadditive.comp_add,SSet.ι_chainComplexMap_f_assoc,
      SSet.ι_chainComplexMap_f_assoc,← Category.assoc, SSet.ιChainComplex_d]
    simpa [Fin.sum_univ_succ,Preadditive.add_comp,Preadditive.neg_comp,hd,sub_eq_add_neg,edge] using hb a
  have nat (l : X ⟶ X) :
      (K X).homologyπ 1 ≫ SSet.homologyMap l R 1 ≫ (K X).homologyι 1 =
      (K X).iCycles 1 ≫ (SSet.chainComplexMap l R).f 1 ≫ (K X).pOpcycles 1 := by
    rw [SSet.homologyMap, homologyπ_naturality_assoc, homology_π_ι]
    simp
  apply (cancel_epi ((K X).homologyπ 1)).mp
  apply (cancel_mono ((K X).homologyι 1)).mp
  rw [Category.assoc, Category.assoc, Category.id_comp, homology_π_ι,
    Preadditive.add_comp, Preadditive.comp_add, nat f, nat g]
  conv => lhs; rw [he]
  simp only [Preadditive.comp_add,iCycles_d_assoc,zero_comp,add_zero]

#check R
#print axioms R
#check K
#print axioms K
#check edge
#print axioms edge
#check tri
#print axioms tri
#check bounds
#print axioms bounds
end P2Chains
