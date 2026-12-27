import Strengthening.LineDegree

/-! Rational-line restriction at the actual interior minimum of a rational polygon. -/
noncomputable section
namespace Strengthening
open RoundFour RoundTwo RoundTwo.Polygon PolarVolumes.Area PolarVolumes.Incidence
open IntermediateField Polynomial Line

/-- Rational translations preserve the joint field. At least one line coordinate
recovers the parameter, even when the first coordinate is constant. -/
theorem I1_field (z b : Plane) (hb : RationalPoint b)
    (hdep : ¬ LinearIndependent ℚ ![1,z 0,z 1]) :
    ∃ (a u : Fin 2 → ℚ) (t : ℝ), u ≠ 0 ∧ onLine a u t = z - b ∧
      (∃ j, u j ≠ 0 ∧ t = ((z-b) j - (a j : ℝ)) / (u j : ℝ)) ∧
      jointField (z-b) = jointField z ∧ jointField z = ℚ⟮t⟯ := by
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have eq : (c 0 : ℝ) + (c 1 : ℝ)*z 0 + (c 2 : ℝ)*z 1 = 0 := by
    simpa [Fin.sum_univ_succ,Algebra.smul_def,add_assoc] using hc
  have hn : c 1 ≠ 0 ∨ c 2 ≠ 0 := by
    by_contra! h
    have h0 : c 0 = 0 := by simpa [h.1,h.2] using eq
    fin_cases j
    · exact hj h0
    · exact hj h.1
    · exact hj h.2
  obtain ⟨x,hx⟩ := hb 0
  obtain ⟨y,hy⟩ := hb 1
  let k := c 0 + c 1*x + c 2*y
  have hk : (k : ℝ) + (c 1 : ℝ)*(z-b) 0 + (c 2 : ℝ)*(z-b) 1 = 0 := by
    simp only [Pi.sub_apply,k,Rat.cast_add,Rat.cast_mul,hx,hy]
    linarith
  obtain ⟨a,u,t,hu,he,hf⟩ := affine_param _ _ k _ _ hn hk
  have heq : ![(z-b) 0,(z-b) 1] = z-b := by funext i; fin_cases i <;> rfl
  rw [heq] at he hf
  have tr := jointField_sub z b hb
  refine ⟨a,u,t,hu,he,?_,tr,tr.symm.trans hf⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  have hi' : (u i : ℝ) ≠ 0 := by exact_mod_cast (show u i ≠ 0 from hi)
  refine ⟨i,hi,?_⟩
  rw [← he,onLine,add_sub_cancel_left,mul_div_cancel_right₀ _ hi']

variable {n : ℕ} {K : Set Plane} (T : VertexCycle n K) (b : Plane) (hb : b ∈ interior K)
  (P : CData n) (ea : Cyclic.specialize P.a (algebraMap ℚ ℝ) = facets T.polygon b)
  (z : Plane) (hz : z ∈ interior K) (hm : IsMinOn (Minimum.area K) (interior K) z)
  (a u : Fin 2 → ℚ) (t : ℝ) (hu : u ≠ 0) (et : onLine a u t = z-b)

include T hb ea hz hm hu et in
theorem I1_gradient (hn : 4 ≤ n) :
    let N := num P a u
    let D := den P a u
    let G := grad P a u
    let W := H P a u
    aeval t N ≠ 0 ∧ aeval t D ≠ 0 ∧ (∀ j, aeval t (G j) = 0) ∧
      N.natDegree ≤ n-3 ∧ (∀ j, (G j).natDegree ≤ 2*n-4) ∧
      n-2 ≤ D.natDegree ∧ D.natDegree ≤ n ∧ N.natDegree < D.natDegree ∧
      W = D * derivative N - N * derivative D ∧ aeval t W = 0 ∧ W ≠ 0 ∧
      W.natDegree = D.natDegree + N.natDegree - 1 ∧
      W.leadingCoeff = ((N.natDegree : ℚ) - D.natDegree) * N.leadingCoeff * D.leadingCoeff := by
  obtain ⟨hN,hD,hF,_⟩ := T.minimum_eval P b hb ea z hz hm
  have en : aeval t (num P a u) ≠ 0 := by rwa [num,eval_res,et]
  have ed : aeval t (den P a u) ≠ 0 := by rwa [den,eval_res,et]
  have eg (j) : aeval t (grad P a u j) = 0 := by rw [grad,eval_res,et,hF]
  have eh : aeval t (H P a u) = 0 := by
    rw [H,map_add,map_mul,map_mul,eg,eg,mul_zero,mul_zero,add_zero]
  have nd : den P a u ≠ 0 := fun e => ed (by rw [e,map_zero])
  have nn : num P a u ≠ 0 := fun e => en (by rw [e,map_zero])
  have d := den_degree P a u nd
  have l := few_fixed P u hu
  have e := degree_num P a u
  have lt : (num P a u).natDegree < (den P a u).natDegree := by omega
  refine ⟨en,ed,eg,e,degree_grad P a u,by omega,by omega,lt,directional P a u,eh,?_⟩
  rw [directional]
  exact Wronskian _ _ nd nn lt

include T hb ea hz hm hu et in
/-- The three cases need no assumption on the branches of the full system. -/
theorem I1_eliminant (hn : 4 ≤ n) :
    ∃ p : ℚ[X], p ≠ 0 ∧ p.natDegree ≤ 2*n-5 ∧ aeval t p = 0 := by
  obtain ⟨_,ed,eg,e,g,_,d,_,_,ew,nw,w,_⟩ :=
    I1_gradient T b hb P ea z hz hm a u t hu et hn
  have nd : den P a u ≠ 0 := fun h => ed (by rw [h,map_zero])
  have df := den_degree P a u nd
  by_cases h : ∃ i, Line.dot (P.a i) u = 0
  · obtain ⟨i,hi⟩ := h
    have hp : 0 < (fixed P u).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
    exact ⟨H P a u,nw,by omega,ew⟩
  have roots (i : Fin n) := slack_root P a u i (fun hi => h ⟨i,hi⟩)
  by_cases rep : ∃ (i j : Fin n) (c : ℚ), j ≠ i ∧
      eval c (slack P a u i) = 0 ∧ eval c (slack P a u j) = 0
  · obtain ⟨i,j,c,ne,hi,hj⟩ := rep
    obtain ⟨hd,h₀,h₁⟩ := Line.support P a u i c hi
    have hr : tailProd P a u i c = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ j⟩) hj
    have hw : eval c (H P a u) = 0 := by
      rw [H,eval_add,eval_mul,eval_mul,h₀,h₁,hr]
      ring
    obtain ⟨r,er⟩ := (dvd_iff_isRoot.mpr (show IsRoot (den P a u) c from hd))
    have hf : aeval t (X - C c) ≠ 0 := by
      rw [er,map_mul] at ed
      exact left_ne_zero_of_mul ed
    obtain ⟨q,eq⟩ := (dvd_iff_isRoot.mpr (show IsRoot (H P a u) c from hw))
    have nq : q ≠ 0 := fun he => nw (by rw [eq,he,mul_zero])
    rw [eq,natDegree_mul (X_sub_C_ne_zero _) nq,natDegree_X_sub_C] at w
    rw [eq,map_mul] at ew
    exact ⟨q,nq,by omega,(mul_eq_zero.mp ew).resolve_left hf⟩
  have m : 2*n-5 = (2*n-4)-1 := by omega
  rw [m]
  refine eliminate_top _ _ _ (by omega) _ (g 0) (g 1) (eg 0) (eg 1) ?_
  intro r s hrel
  have orth (i : Fin n) : Line.dot (P.a i) ![r,s] = 0 := by
    obtain ⟨c,hc⟩ := roots i
    obtain ⟨_,h₀,h₁⟩ := Line.support P a u i c hc
    obtain ⟨hnz,ht⟩ := support_num P a u i c hc (fun j hj e => rep ⟨i,j,c,hj,hc,e⟩)
    have he := congrArg (eval c) hrel
    rw [eval_add,eval_mul,eval_mul,eval_C,eval_C,h₀,h₁,eval_zero] at he
    apply (mul_eq_zero.mp (show (eval c (num P a u) * tailProd P a u i c) *
        Line.dot (P.a i) ![r,s] = 0 by
      change _ * ((P.a i).1 * r + (P.a i).2 * s) = 0
      linear_combination he)).resolve_left (mul_ne_zero hnz ht)
  have hu' : ![r,s] = (0 : Fin 2 → ℚ) := by
    by_contra ne
    exact (P.adj P.apex).ne' (det_zero ne (orth P.apex) (orth (P.σ P.apex)))
  exact ⟨congrFun hu' 0,congrFun hu' 1⟩

/-- Both degrees at the actual minimum of an arbitrary rational generating hull.
The count refers to extreme points, so redundant input generators are allowed. -/
theorem I1 {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hd : (interior (convexHull ℝ s)).Nonempty) (hn : 4 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ))
    (z : Plane) (hz : z ∈ interior (convexHull ℝ s))
    (hm : IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z)
    (hdep : ¬ LinearIndependent ℚ ![1,z 0,z 1]) :
    let V := Minimum.area (convexHull ℝ s) z
    FiniteDimensional ℚ (jointField z) ∧ ℚ⟮V⟯ ≤ jointField z ∧
    Module.finrank ℚ ℚ⟮V⟯ ≤ jointDegree z ∧ jointDegree z ≤ 2*n-5 ∧
    (∃ t : ℝ, jointField z = ℚ⟮t⟯) ∧ FiniteDimensional ℚ ℚ⟮V⟯ := by
  have h3 : 3 ≤ n := by omega
  obtain ⟨_,⟨T⟩,⟨b,hb,hr⟩,h⟩ := polygon_point_bound hs hq hd h3 count
  obtain ⟨⟨P,ea⟩,hP⟩ := h T b hb hr
  obtain ⟨_,_,hmin⟩ := hP P ea
  obtain ⟨_,_,_,_,_,hf,hj,hi,hle,_⟩ := hmin z hz hm
  obtain ⟨a,u,t,hu,et,_,_,eq⟩ := I1_field z b hr hdep
  obtain ⟨p,np,dp,ep⟩ := I1_eliminant T b hb P ea z hz hm a u t hu et hn
  have alg : IsAlgebraic ℚ t := ⟨p,np,ep⟩
  refine ⟨hj,hi,hle,?_,⟨t,eq⟩,hf⟩
  rw [jointDegree,eq,IntermediateField.adjoin.finrank alg.isIntegral]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ t ep) np).trans dp


/-- A simultaneous form at the unique minimum. Every rational interior origin
gives a presentation with positive slacks and a surviving area quotient
at the very parameter generating the joint field. -/
theorem line_minimum {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hd : (interior (convexHull ℝ s)).Nonempty) (hn : 4 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ)) :
    let K := convexHull ℝ s
    ∃! z, z ∈ interior K ∧ IsMinOn (Minimum.area K) (interior K) z ∧
      0 < Minimum.area K z ∧
      (¬ LinearIndependent ℚ ![1,z 0,z 1] →
        ∀ b ∈ interior K, RationalPoint b →
          ∃ (T : VertexCycle n K) (P : CData n) (a u : Fin 2 → ℚ) (t : ℝ),
            Cyclic.specialize P.a (algebraMap ℚ ℝ) = facets T.polygon b ∧
            u ≠ 0 ∧ onLine a u t = z-b ∧
            ℚ⟮Minimum.area K z⟯ ≤ jointField z ∧ jointField z = ℚ⟮t⟯ ∧
            (∀ i, 0 < aeval t (slack P a u i)) ∧
            aeval t (den P a u) ≠ 0 ∧
            Minimum.area K z = aeval t (num P a u) / aeval t (den P a u) ∧
            ∃ p : ℚ[X], p ≠ 0 ∧ p.natDegree ≤ 2*n-5 ∧ aeval t p = 0) := by
  intro K
  have h3 : 3 ≤ n := by omega
  let : NeZero n := ⟨by omega⟩
  obtain ⟨⟨z,⟨hz,hm⟩,uniq⟩,⟨T⟩,⟨b₀,hb₀,_⟩,hT⟩ := polygon_point_bound hs hq hd h3 count
  have hp := (Geometry.area T.polygon b₀ (by rwa [T.body]) z (by rwa [T.body])).2.2.1
  rw [T.body] at hp
  refine ⟨z,⟨hz,hm,hp,?_⟩,fun y hy => uniq y ⟨hy.1,hy.2.1⟩⟩
  intro hdep b hb hr
  obtain ⟨⟨P,ea⟩,_⟩ := hT T b hb hr
  obtain ⟨a,u,t,hu,et,_,_,hf⟩ := I1_field z b hr hdep
  have hsub := (I1 hs hq hd hn count z hz hm hdep).2.1
  obtain ⟨hD,hV⟩ := T.area b hb P ea z hz
  refine ⟨T,P,a,u,t,ea,hu,et,hsub,hf,?_,by rwa [den,eval_res,et],?_,
    I1_eliminant T b hb P ea z hz hm a u t hu et hn⟩
  · intro i
    have hi := (Geometry.area T.polygon b (by rwa [T.body]) z (by rwa [T.body])).1 i
    rw [← ea] at hi
    have hmap : MvPolynomial.map (algebraMap ℚ ℝ) (Cyclic.l (P.a i)) =
        Cyclic.l (Cyclic.specialize P.a (algebraMap ℚ ℝ) i) := by
      simp only [Cyclic.l,Cyclic.specialize,map_sub,map_one,map_mul,map_add,
        MvPolynomial.map_C,MvPolynomial.map_X]
    rw [slack,eval_res,et,evalAt,RingHom.comp_apply,hmap,Clearing.atPair_l]
    exact hi
  · rw [num,den,eval_res,eval_res,et]
    exact hV

end Strengthening
