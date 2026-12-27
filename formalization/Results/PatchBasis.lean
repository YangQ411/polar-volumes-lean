import Results.ClosedQuadrant
import Results.AnalyticChart

noncomputable section
namespace PolarVolumes.Analytic.Patch
open Area GoodCone Transverse Transverse.Label ReebSlice
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
variable (P : Patch v)
  (hh : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)

private def supportPair (a b : Plane) : ℝ × Plane :=
  (wedge a b, ![a 1 - b 1, b 0 - a 0])

private lemma support_dot (a b x : Plane) :
    (supportPair a b).1 + dot x (supportPair a b).2 = wedge (a - x) (b - x) := by
  simp [supportPair,dot,wedge]
  ring

include P hh in
omit [Fintype ι] [Nonempty ι] in
private lemma lifted_det (i j k : ι) :
    (PentagonToric.det (v i) (v j) (v k) : ℝ) =
      wedge (F.p i - F.p k) (F.p j - F.p k) := by
  have x (l : ι) : ((v l).1 : ℝ) = F.p l 0 := by
    simpa [form,dot] using hh (0,![1,0]) l
  have y (l : ι) : ((v l).2.1 : ℝ) = F.p l 1 := by
    simpa [form,dot] using hh (0,![0,1]) l
  simp [PentagonToric.det,P.hv,wedge,x,y]
  ring

include P hh in
private lemma patch_orientation (hz : z ∈ interior F.body) (ne : P.i ≠ P.j) :
    0 < wedge (F.p P.i - z) (F.p P.j - z) := by
  let u := supportPair (F.p P.i) (F.p P.j)
  have hu : u ∈ dual v := by
    intro k
    rw [hh,support_dot]
    by_cases hi : k = P.i
    · simp [hi,wedge]
    by_cases hj : k = P.j
    · simp [hj,wedge]
    rw [← lifted_det P hh]
    exact_mod_cast (P.hp k hi hj).le
  have hn : u ≠ 0 := by
    intro he
    apply ne
    apply F.inj
    have ha := congrFun (congrArg Prod.snd he) 0
    have hb := congrFun (congrArg Prod.snd he) 1
    simp [u,supportPair] at ha hb
    exact plane_ext (by linarith) (by linarith)
  have hp := (positive_iff F v hh z).mpr hz u hu hn
  rw [dir_pair,support_dot] at hp
  linarith

private def pairMap (a b : Plane) : End2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun t => ![dot a t,dot b t]
    map_add' := by intro x y; ext j; fin_cases j <;> simp [dot] <;> ring
    map_smul' := by intro c x; ext j; fin_cases j <;> simp [dot] <;> ring }

private lemma pair_det (a b : Plane) : (pairMap a b).det = wedge a b := by
  rw [det_two]
  have hm (d : Plane) : pairMap a b d = ![dot a d,dot b d] := rfl
  simp [hm,dot,wedge]

private lemma dual_basis (a b : Plane) (hp : 0 < wedge a b) :
    ∃ A : Plane ≃L[ℝ] Plane, ∀ t, dot a (A t) = t 0 ∧ dot b (A t) = t 1 := by
  have hu : IsUnit (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (pairMap a b).toLinearMap).det := by
    rw [LinearMap.det_toMatrix]
    exact isUnit_iff_ne_zero.mpr ((pair_det a b).symm ▸ hp).ne'
  let D := (LinearEquiv.ofIsUnitDet hu).toContinuousLinearEquiv
  refine ⟨D.symm,fun t => ?_⟩
  exact ⟨congrFun (D.apply_symm_apply t) 0, congrFun (D.apply_symm_apply t) 1⟩

private lemma wedge_ratio (a b c q : Plane) (ha : 1 + 3 * dot a q = 0)
    (hb : 1 + 3 * dot b q = 0) :
    wedge a b * (1 + 3 * dot c q) = wedge (a-c) (b-c) := by
  unfold dot at ha hb ⊢
  simp only [wedge,Pi.sub_apply]
  linear_combination (c 0*b 1 - c 1*b 0) * ha + (a 0*c 1 - a 1*c 0) * hb

/-- The unimodular analytic chart determines the transverse vertex frame.
Its distinguished labels vanish at the vertex and all others are positive. -/
theorem basis_exists (P : Patch v)
    (hh : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
    (hz : z ∈ interior F.body) :
    ∃ U : Frame v F z, U.i 0 = P.i ∧ U.i 1 = P.j ∧ U.q ∈ Transverse.body v z ∧
      ∀ i ∈ U.rest, 0 < ℓ v z U.q i := by
  classical
  have ne : P.i ≠ P.j := by
    intro e
    have hd := P.hd
    rw [e,show PentagonToric.det (v P.j) (v P.j) P.c = 0 by unfold PentagonToric.det; ring] at hd
    contradiction
  have hp := patch_orientation P hh hz ne
  have hw : 0 < wedge (normal F z P.i) (normal F z P.j) := by
    have he : wedge (normal F z P.i) (normal F z P.j) =
        9 * wedge (F.p P.i-z) (F.p P.j-z) := by
      simp [normal,wedge]
      ring
    rw [he]
    exact mul_pos (by norm_num) hp
  obtain ⟨A,ha⟩ := dual_basis _ _ hw
  let I : Fin 2 → ι := ![P.i,P.j]
  have hA (t : Plane) (j : Fin 2) : dot (normal F z (I j)) (A t) = t j := by
    fin_cases j
    · exact (ha t).1
    · exact (ha t).2
  let U : Frame v F z := Frame.ofBasis hh I ne A hA
  have h₀ (j : Fin 2) : ℓ v z U.q (U.i j) = 0 := by
    simpa using U.labels 0 j
  have hi : ℓ v z U.q P.i = 0 := h₀ 0
  have hj : ℓ v z U.q P.j = 0 := h₀ 1
  have hr (k : ι) : ℓ v z U.q k = 1 + 3 * dot (F.p k - z) U.q := by
    rw [affine v F z hh]
    simp [normal,dot]
    ring
  have hpos (k : ι) (ki : k ≠ P.i) (kj : k ≠ P.j) : 0 < ℓ v z U.q k := by
    rw [hr] at hi hj ⊢
    have he := wedge_ratio _ _ (F.p k-z) _ hi hj
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,← lifted_det P hh] at he
    apply pos_of_mul_pos_right _ hp.le
    rw [he]
    exact_mod_cast P.hp k ki kj
  refine ⟨U,rfl,rfl,?_,?_⟩
  · intro k
    have hk : 0 ≤ ℓ v z U.q k := by
      by_cases ki : k = P.i
      · rw [ki,hi]
      by_cases kj : k = P.j
      · rw [kj,hj]
      exact (hpos k ki kj).le
    unfold ℓ at hk
    linarith
  · intro k hk
    change k ∈ (Finset.univ.erase P.i).erase P.j at hk
    exact hpos k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1

end PolarVolumes.Analytic.Patch
end