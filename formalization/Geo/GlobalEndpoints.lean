import Geo.GlobalStrata

/-! The actual normalized closed sides, their two endpoints and the
existence of all three link strata. -/
open Set P2B P3A Filter Topology Module
noncomputable section
namespace Geo

variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
  {M : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}
  {n : Z 3} {v : P6.Dual}

namespace Polyhedral
theorem convex_face (p : Polyhedral M b W) :
    Convex ℝ (face (range M) n) := by
  rintro x ⟨hx,xn⟩ y ⟨hy,yn⟩ a c ha hc he
  refine ⟨p.link.convex hx hy ha hc he,?_⟩
  change a * x (ivec n) + c * y (ivec n) = 0
  rw [xn,yn,mul_zero,mul_zero,add_zero]

/-- A real coordinate separating two points is injective on the side
because the side lies on a single affine line. -/
theorem face_coordinate (p : Polyhedral M b W) (hn : n ∈ W) :
    ∃ u : E 3, InjOn (fun x : P6.Dual => x u) (face (range M) n) := by
  obtain ⟨pn,x,hx,y,hy,ne,hxn,hyn⟩ := ((p.labels _).mp hn).1
  have hh : ∃ u, y u ≠ x u := by
    by_contra! h
    exact ne (ContinuousLinearMap.ext h)
  obtain ⟨u,hu⟩ := hh
  refine ⟨u,?_⟩
  rintro v ⟨hv,vn⟩ w ⟨hw,wn⟩ he
  change v u = w u at he
  rw [p.normalized] at hv hw hx hy
  by_contra diff
  let d := u - (2*v u) • b
  have zv : v d = 0 := by
    unfold d
    rw [map_sub,map_smul,hv.1,smul_eq_mul]
    ring
  have zw : w d = 0 := by
    unfold d
    rw [map_sub,map_smul,hw.1,smul_eq_mul,he]
    ring
  obtain ⟨c,hc⟩ := annihilator_line hv.1 hw.1 diff (primitive_nonzero pn) vn wn zv zw
  have same (q : P6.Dual) (hq : q ∈ slice b W) (qn : q (ivec n) = 0) : q u = v u := by
    have h := congrArg q hc
    unfold d at h
    rw [map_smul,qn,smul_zero,map_sub,map_smul,hq.1,smul_eq_mul] at h
    linarith only [h]
  exact hu ((same y hy hyn).trans (same x hx hxn).symm)

theorem endpoint {u : E 3} (p : Polyhedral M b W) (hn : n ∈ W)
    (inj : InjOn (fun x : P6.Dual => x u) (face (range M) n))
    (hv : v ∈ face (range M) n)
    (bound : (∀ w ∈ face (range M) n, v u ≤ w u) ∨
      (∀ w ∈ face (range M) n, w u ≤ v u)) :
    v ∈ (range M).extremePoints ℝ := by
  refine ⟨hv.1,?_⟩
  intro x hx y hy seg
  have hn' := mem_actives.mpr ⟨hn,hv.2⟩
  have xf : x ∈ face (range M) n := ⟨hx,p.zero_left hn' hx hy seg⟩
  have yf : y ∈ face (range M) n := ⟨hy,p.zero_left hn' hy hx (by rwa [openSegment_symm])⟩
  obtain ⟨a,c,ha,hc,eq,he⟩ := seg
  have h : a * x u + c * y u = v u := congrArg (fun z : P6.Dual => z u) he
  have e : a * v u + c * v u = v u := by rw [← add_mul,eq,one_mul]
  apply inj xf hv
  change x u = v u
  rcases bound with l | r
  · exact le_antisymm (le_of_not_gt (fun hgt =>
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hgt ha)
        (mul_le_mul_of_nonneg_left (l _ yf) hc.le)).ne (e.trans h.symm))) (l _ xf)
  · exact le_antisymm (r _ xf) (le_of_not_gt (fun hgt =>
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hgt ha)
        (mul_le_mul_of_nonneg_left (r _ yf) hc.le)).ne (h.trans e.symm)))

theorem endpoints (p : Polyhedral M b W) (hn : n ∈ W) :
    ∃ x ∈ (range M).extremePoints ℝ, ∃ y ∈ (range M).extremePoints ℝ, x ≠ y ∧
    face (range M) n = segment ℝ x y ∧
    face (range M) n ∩ (range M).extremePoints ℝ = {x,y} := by
  obtain ⟨u,inj⟩ := p.face_coordinate hn
  obtain ⟨_,v,hv,w,hw,diff,vn,wn⟩ := ((p.labels _).mp hn).1
  have vf : v ∈ face (range M) n := ⟨hv,vn⟩
  have wf : w ∈ face (range M) n := ⟨hw,wn⟩
  have hk : IsCompact (face (range M) n) :=
    p.link.compact.inter_right (isClosed_eq
      (show Continuous (fun x : P6.Dual => x (ivec n)) by fun_prop) continuous_const)
  have hc : Continuous (fun x : P6.Dual => x u) := by fun_prop
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn ⟨v,vf⟩ hc.continuousOn
  obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn ⟨v,vf⟩ hc.continuousOn
  have lt : x u < y u := lt_of_le_of_ne (hmin hy) (by
    intro e
    have const (z : P6.Dual) (hz : z ∈ face (range M) n) : z u = x u :=
      le_antisymm ((hmax hz).trans e.ge) (hmin hz)
    exact diff (inj wf vf ((const _ wf).trans (const _ vf).symm)))
  have ex := p.endpoint hn inj hx (Or.inl (fun _ h => hmin h))
  have ey := p.endpoint hn inj hy (Or.inr (fun _ h => hmax h))
  have hne : x ≠ y := fun he => lt.ne (congrArg (fun z : P6.Dual => z u) he)
  have hs : face (range M) n = segment ℝ x y := by
    refine Subset.antisymm ?_ (p.convex_face.segment_subset hx hy)
    intro z hz
    let a := (y u - z u) / (y u - x u)
    let c := (z u - x u) / (y u - x u)
    have hd := sub_pos.mpr lt
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (hmax hz)) hd.le
    have hb : 0 ≤ c := div_nonneg (sub_nonneg.mpr (hmin hz)) hd.le
    have e : a + c = 1 := by unfold a c; rw [← add_div]; field_simp; ring
    refine ⟨a,c,ha,hb,e,inj (p.convex_face hx hy ha hb e) hz ?_⟩
    change a * x u + c * y u = z u
    unfold a c
    field_simp
    ring
  refine ⟨x,ex,y,ey,hne,hs,?_⟩
  ext z
  constructor
  · rintro ⟨hz,he⟩
    by_cases hxz : x = z
    · exact Or.inl hxz.symm
    by_cases hyz : y = z
    · exact Or.inr hyz.symm
    rw [hs] at hz
    exact (hxz (he.2 hx.1 hy.1 (mem_openSegment_of_ne_left_right hxz hyz hz))).elim
  · rintro (rfl | h)
    · exact ⟨hx,ex⟩
    · rw [mem_singleton_iff.mp h]
      exact ⟨hy,ey⟩

#check endpoints
#print axioms endpoints
end Polyhedral
end Geo
