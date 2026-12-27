import Wach.BoundSupport
import Wach.BoundAffine

noncomputable section
namespace Wach.Frame
open MvPolynomial Wach.Bound Wach.Bound.Cyclic

variable {K L : Type} [Field K] [Field L] (P : Frame K 4)
def homogSlack (i : Fin 4) : MvPolynomial (Fin 3) K :=
  C (P.c i) * X 2 + (C (P.w i).1 * X 0 + C (P.w i).2 * X 1)

def homogAdj : MvPolynomial (Fin 3) K :=
  C (P.alpha 0) * P.homogSlack 0 + C (P.beta 0) * P.homogSlack 2

def quartic (w : Residues K) (d : Pt K) : MvPolynomial (Fin 3) K :=
  C (2 : K)⁻¹ * (C (w.1 * P.slope d) * (∏ i, P.homogSlack i) -
    P.homogAdj * ∑ i, C (w.2 i * dot (P.w i) d) *
      (∏ j ∈ Finset.univ.erase i, P.homogSlack j))

def affQuartic (w : Residues K) (d : Pt K) := Zchart (P.quartic w d)
def removePoly := Zchart (P.homogAdj * ∏ i, P.homogSlack i)

def eqIdeal (w : Residues K) : Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span {P.affQuartic w (1,0), P.affQuartic w (0,1)}

theorem quartic_hom (w : Residues K) (d : Pt K) : (P.quartic w d).IsHomogeneous 4 := by
  have g (i : Fin 4) : (P.homogSlack i).IsHomogeneous 1 :=
    ((isHomogeneous_X _ _).C_mul _).add
      (((isHomogeneous_X _ _).C_mul _).add ((isHomogeneous_X _ _).C_mul _))
  have m (s : Finset (Fin 4)) : (∏ i ∈ s, P.homogSlack i).IsHomogeneous s.card := by
    simpa using IsHomogeneous.prod s P.homogSlack (fun _ => 1) (fun i _ => g i)
  have n : P.homogAdj.IsHomogeneous 1 := ((g 0).C_mul _).add ((g 2).C_mul _)
  unfold quartic
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.sub
  · apply IsHomogeneous.C_mul
    simpa using m Finset.univ
  · apply IsHomogeneous.mul (n := 3) n
    apply IsHomogeneous.sum
    intro i _
    apply IsHomogeneous.C_mul
    simpa using m (Finset.univ.erase i)

theorem eval_affQuartic [CharZero K] (h : P.Proper) (w : Residues K) (d : Pt K)
    (x : Fin 2 → K) :
    aeval x (P.affQuartic w d) = P.cleared w (x 0,x 1) d / 2 := by
  have l (i : Fin 4) : aeval x (Zchart (P.homogSlack i)) = P.slack (x 0,x 1) i := by
    simp [homogSlack,Zchart,slack,dot]
  rw [← P.eqForm_affine h]
  simp only [affQuartic,quartic,homogAdj,map_mul,map_add,map_sum,map_prod,map_sub,l,
    show ∀ r : K, Zchart (C r : MvPolynomial (Fin 3) K) = C r by intro r; simp [Zchart],
    aeval_C,show ∀ r : K, algebraMap K K r = r from fun _ => rfl,eqForm,linNum,div_eq_mul_inv]
  simp only [mul_left_comm,mul_comm,mul_assoc]

theorem eval_remove (h : P.Proper) (x : Fin 2 → K) :
    aeval x P.removePoly = P.A (x 0,x 1) * P.D (x 0,x 1) := by
  have l (i : Fin 4) : aeval x (Zchart (P.homogSlack i)) = P.slack (x 0,x 1) i := by
    simp [homogSlack,Zchart,slack,dot]
  rw [← P.num_slack h]
  simp only [removePoly,homogAdj,map_mul,map_add,map_prod,l,
    show ∀ r : K, Zchart (C r : MvPolynomial (Fin 3) K) = C r by intro r; simp [Zchart],
    aeval_C,show ∀ r : K, algebraMap K K r = r from fun _ => rfl,linNum,D]

def mapResidues (f : K →+* L) (w : Residues K) : Residues L := (f w.1,fun i => f (w.2 i))

theorem proper_ext (h : P.Proper) (f : K →+* L) : (P.map f).Proper := by
  have m (i j : Fin 4) :
      (P.map f).slack ((P.map f).v j) i = f (P.slack (P.v j) i) := P.map_slack f _ _
  refine ⟨P.map_incident f h.1,(map_ne_zero_iff f f.injective).mpr h.2.1,?_,?_,?_⟩
  · intro i
    rw [P.map_k]
    exact (map_ne_zero_iff f f.injective).mpr (h.2.2.1 _)
  · intro i
    rw [H,m]
    exact (map_ne_zero_iff f f.injective).mpr (h.2.2.2.1 _)
  · intro i
    rw [J,m]
    exact (map_ne_zero_iff f f.injective).mpr (h.2.2.2.2 _)

theorem transverse_ext (t : P.transverseRows) (f : K →+* L) : (P.map f).transverseRows := by
  intro i
  simpa [det,map] using (map_ne_zero_iff f f.injective).mpr (t i)

theorem active_ext {w : Residues K} (a : active w) (f : K →+* L) :
    active (mapResidues f w) := by
  refine ⟨(map_ne_zero_iff f f.injective).mpr a.1,
    fun i => (map_ne_zero_iff f f.injective).mpr (a.2.1 i),?_⟩
  simpa [mapResidues] using f.injective.ne a.2.2

theorem ext_alpha (f : K →+* L) (i : Fin 4) :
    (P.map f).alpha i = f (P.alpha i) ∧ (P.map f).beta i = f (P.beta i) := by
  have m (i j : Fin 4) :
      (P.map f).slack ((P.map f).v j) i = f (P.slack (P.v j) i) := P.map_slack f _ _
  simp [alpha,beta,m,map_k]

theorem quartic_at_zero [Algebra K L] (x : Fin 3 → L) (hz : x 2 = 0)
    (w : Residues K) (d : Pt K) :
    let f := algebraMap K L
    let Q := P.map f
    aeval x (P.quartic w d) =
      Q.eqForm (mapResidues f w) (fun i => dot (Q.w i) (x 0,x 1)) (mapPt f d) / 2 := by
  intro f Q
  have l (i : Fin 4) : aeval x (P.homogSlack i) = dot (Q.w i) (x 0,x 1) := by
    simp [homogSlack,Q,map,dot,hz,f]
  have u (i : Fin 4) : dot (Q.w i) (mapPt f d) = f (dot (P.w i) d) := by
    simp [mapPt,dot,Q,map]
  simp only [quartic,homogAdj,map_mul,map_add,map_sum,map_prod,map_sub,l,aeval_C,
    eqForm,mapResidues,slope,linNum,u,div_eq_mul_inv]
  simp only [Q,(P.ext_alpha f 0).1,(P.ext_alpha f 0).2,f,map_inv₀,map_ofNat,
    mul_left_comm,mul_comm,mul_assoc]

theorem infinity [CharZero K] (h : P.Proper) (t : P.transverseRows) {w : Residues K}
    (a : active w) (x : Fin 3 → AlgebraicClosure K) (hz : x 2 = 0)
    (hf : aeval x (P.quartic w (1,0)) = 0) (hg : aeval x (P.quartic w (0,1)) = 0) :
    x = 0 := by
  let f := algebraMap K (AlgebraicClosure K)
  let Q := P.map f
  let L := fun i => dot (Q.w i) (x 0,x 1)
  have e (d : Pt (AlgebraicClosure K)) : Q.eqForm (mapResidues f w) L d = 0 := by
    have e1 : Q.eqForm (mapResidues f w) L (1,0) = 0 := by
      rw [P.quartic_at_zero x hz] at hf
      simpa [mapPt,f,L,Q] using hf
    have e2 : Q.eqForm (mapResidues f w) L (0,1) = 0 := by
      rw [P.quartic_at_zero x hz] at hg
      simpa [mapPt,f,L,Q] using hg
    rw [eqForm_coord,e1,e2,mul_zero,mul_zero,zero_add]
  have r := Q.no_infinity (P.proper_ext h f) (P.transverse_ext t f)
    (active_ext a f) (x 0,x 1) e
  funext i
  fin_cases i
  · exact congrArg Prod.fst r
  · exact congrArg Prod.snd r
  · exact hz

theorem total_length [CharZero K] (h : P.Proper) (t : P.transverseRows) {w : Residues K}
    (a : active w) :
    (P.affQuartic w (1,0)).totalDegree = 4 ∧ (P.affQuartic w (0,1)).totalDegree = 4 ∧
    IsRelPrime (Affine.leading (P.quartic w (1,0))) (Affine.leading (P.quartic w (0,1))) ∧
    IsRelPrime (P.quartic w (1,0)) (P.quartic w (0,1)) ∧
    Module.Finite K (MvPolynomial (Fin 2) K ⧸ P.eqIdeal w) ∧
    Module.finrank K (MvPolynomial (Fin 2) K ⧸ P.eqIdeal w) = 16 := by
  obtain ⟨u,v,g,r⟩ := Affine.degrees (by decide : 0 < 4) (P.quartic_hom w (1,0))
    (P.quartic_hom w (0,1)) (P.infinity h t a)
  exact ⟨u,v,g,r,Affine.dimension (by decide : 0 < 4) (P.quartic_hom w (1,0))
    (P.quartic_hom w (0,1)) (P.infinity h t a)⟩
end Wach.Frame
