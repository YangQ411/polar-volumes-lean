import Frame

noncomputable section
open P3A P2B P4 P6 Module Submodule
namespace P3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem splitZero (K : Submodule ℂ V) {x y : V}
    (hx : x ∈ K) (hy : y ∈ Kᗮ) (eq : x + y = 0) : x = 0 ∧ y = 0 := by
  have h := Submodule.disjoint_def'.mp K.orthogonal_disjoint x hx (-y) (Kᗮ.neg_mem hy)
    (eq_neg_of_add_eq_zero_left eq)
  exact ⟨h, by rwa [h,zero_add] at eq⟩

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

private def sliceLinear (e x y : V) : D →L[ℝ] V where
  toFun v := v.1 • ((-Complex.I) • e) + (v.2.1 • x + v.2.2 • y)
  map_add' v w := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' r v := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_assoc,smul_add, RingHom.id_apply]
  cont := by fun_prop

private theorem splitRadial (e : V) (he : e ≠ 0) (t r : ℝ)
    (z : (ℂ ∙ e)ᗮ) (eq : t • e + (r • ((-Complex.I) • e) + (z : V)) = 0) :
    t = 0 ∧ r = 0 ∧ z = 0 := by
  have cast (s : ℝ) (v : V) : (s : ℂ) • v = s • v := algebraMap_smul ℂ s v
  rw [← add_assoc, ← cast t, ← cast r, smul_smul, ← add_smul] at eq
  obtain ⟨a,b⟩ := splitZero (ℂ ∙ e) (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩) z.property eq
  have h := (smul_eq_zero.mp a).resolve_right he
  exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h,
    Subtype.ext b⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [MulAction T X] [ContinuousSMul T X] [FaithfulSMul T X] [FiniteDimensional ℂ V]

set_option maxHeartbeats 2400000

/-- Choose the two transverse complex vectors from the stabilizer weight lines.
The first transverse real vector is minus J applied to the Reeb velocity. -/
theorem makeFrame (d : Point X V) (b : E 3) (hb : d.v b ≠ 0) : Nonempty (Frame d b) := by
  let W := (ℂ ∙ d.v b)ᗮ
  obtain ⟨_,_,_,U,L,B,hu,_,dl,dr,left,right,_⟩ := d.corner b hb
  obtain ⟨x,hx,_⟩ := finrank_eq_one_iff'.mp dl
  obtain ⟨y,hy,_⟩ := finrank_eq_one_iff'.mp dr
  let a : W := x.val
  let c : W := y.val
  have ha : a ≠ 0 := fun h => hx (Subtype.ext h)
  have hc : c ≠ 0 := fun h => hy (Subtype.ext h)
  refine ⟨⟨B,sliceLinear (d.v b) a.val c.val,?_,?_,?_,?_⟩⟩
  · change (1:ℝ) • _ + ((0:ℂ) • a.val + (0:ℂ) • c.val) = _
    simp
  · intro i
    cases i <;> simp [sliceLinear,P5.insert]
  · intro t v eq
    obtain ⟨⟨s,u⟩,hs⟩ := B.A.surjective b
    have rel : d.v b = s • d.v (ivec B.w) := by
      rw [← hs,B.real_eq,map_add,map_smul,show d.v (B.F.symm u) = 0 from
        (B.F.symm u).property,add_zero]
    have ns : s ≠ 0 := by intro h; apply hb; rw [rel,h,zero_smul]
    have ew : d.v (ivec B.w) = s⁻¹ • d.v b := by rw [rel,inv_smul_smul₀ ns]
    rw [ew,smul_smul] at eq
    obtain ⟨ht,hr,hz⟩ := splitRadial _ hb (t*s⁻¹) v.1 (v.2.1 • a + v.2.2 • c) eq
    obtain ⟨h₁,h₂⟩ := splitZero L (L.smul_mem v.2.1 x.property) (Lᗮ.smul_mem v.2.2 y.property) hz
    exact ⟨(mul_eq_zero.mp ht).resolve_right (inv_ne_zero ns),
      Prod.ext hr (Prod.ext ((smul_eq_zero.mp h₁).resolve_right ha)
        ((smul_eq_zero.mp h₂).resolve_right hc))⟩
  · intro h v
    let u : T2 := fun i => if i = 0 then h.1 else h.2
    let k := B.e.symm u
    have coord : (coordinates B).symm (1,h) = k.val := by
      change B.Q (1,u) = (B.e.symm u).val
      rw [B.split_eq,map_one,one_mul]
    have ha' : jet d.A d.p k.val a.val = (h.1 : ℂ) • a.val := by
      rw [← hu k a,left k a x.property,show B.e k = u from B.e.apply_symm_apply u]
      rfl
    have hc' : jet d.A d.p k.val c.val = (h.2 : ℂ) • c.val := by
      rw [← hu k c,right k c y.property,show B.e k = u from B.e.apply_symm_apply u]
      rfl
    rw [coord]
    change v.1 • ((-Complex.I) • d.v b) +
      (((h.1:ℂ)*v.2.1) • a.val + ((h.2:ℂ)*v.2.2) • c.val) =
      jet d.A d.p k.val (v.1 • ((-Complex.I) • d.v b) + (v.2.1 • a.val + v.2.2 • c.val))
    rw [map_add,map_smul,d.complex k,jet_fix _ _ b _ (d.velocity b) k,map_add,
      d.complex k,d.complex k,ha',hc',smul_smul,smul_smul,
      mul_comm (h.1 : ℂ),mul_comm (h.2 : ℂ)]

#check makeFrame
#print axioms makeFrame
end P3
