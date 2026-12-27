import Results.CanonicalFrame

noncomputable section
namespace PolarVolumes.Analytic
open Toric Moment Set
open PentagonToric (Vec det)
open scoped Classical
variable {ι : Type} {v : ι → Vec}

def sameOrbit (x y : target v) : Prop := ∃ t : W, ∃ ht : t ∈ torus, act t ht x = y
def zeros (x : target v) : Set (lattice v) := {a | x.val a = 0}

theorem preserves_zeros {x y : target v} (h : sameOrbit x y) : zeros x = zeros y := by
  obtain ⟨t,ht,rfl⟩ := h
  ext m
  change x.val m = 0 ↔ χ t m.val * x.val m = 0
  simp [mul_eq_zero,χ_ne ht]

namespace Patch
variable (P : Patch v)

def param (t : W) : W :=
  ![χ t ((v P.i).1,(v P.j).1,P.c.1), χ t ((v P.i).2.1,(v P.j).2.1,P.c.2.1),
    χ t ((v P.i).2.2,(v P.j).2.2,P.c.2.2)]

theorem param_ne {t : W} (ht : t ∈ torus) : P.param t ∈ torus := by
  intro i
  fin_cases i <;> exact χ_ne ht _

theorem param_χ {t : W} (ht : t ∈ torus) (a : Vec) :
    χ (P.param t) a = χ t (ev (v P.i) a,ev (v P.j) a,ev P.c a) := by
  change χ t ((v P.i).1,(v P.j).1,P.c.1) ^ a.1 *
    χ t ((v P.i).2.1,(v P.j).2.1,P.c.2.1) ^ a.2.1 *
    χ t ((v P.i).2.2,(v P.j).2.2,P.c.2.2) ^ a.2.2 = _
  rw [← χ_scale,← χ_scale,← χ_scale,← χ_add ht,← χ_add ht]
  congr 1
  ext <;> simp [ev] <;> ring

theorem param_weights {t : W} (ht : t ∈ torus) (k : Fin 3) :
    χ (P.param t) (P.weights k) = t k := by
  have h : det (v P.j) P.c (v P.i) = 1 := by rw [← cyclic_det,P.hd]
  have h' : det P.c (v P.i) (v P.j) = 1 := by rw [← cyclic_det,h]
  rw [P.param_χ ht]
  fin_cases k
  · change χ t (ev (v P.i) (cross (v P.j) P.c),ev (v P.j) (cross (v P.j) P.c),
      ev P.c (cross (v P.j) P.c)) = t 0
    rw [ev_left,ev_right,ev_cross,h]
    simp [χ]
  · change χ t (ev (v P.i) (cross P.c (v P.i)),ev (v P.j) (cross P.c (v P.i)),
      ev P.c (cross P.c (v P.i))) = t 1
    rw [ev_left,ev_right,ev_cross,h']
    simp [χ]
  · change χ t (ev (v P.i) (cross (v P.i) (v P.j)),ev (v P.j) (cross (v P.i) (v P.j)),
      ev P.c (cross (v P.i) (v P.j))) = t 2
    rw [ev_left,ev_right,ev_cross,P.hd]
    simp [χ]

variable [Fintype ι]

theorem orbit_iff (x y : target v) (hx : x ∈ P.source) (hy : y ∈ P.source) :
    sameOrbit x y ↔ ∀ k, P.read x k = 0 ↔ P.read y k = 0 := by
  constructor
  · rintro ⟨t,ht,rfl⟩ k
    rw [P.read_act ht x hx,diagonal,mul_eq_zero,or_iff_right (χ_ne ht _)]
  intro h
  let t : W := fun k => if P.read x k = 0 then 1 else P.read y k / P.read x k
  have ht : t ∈ torus := by
    intro i
    unfold t
    split
    · exact one_ne_zero
    · next hn => exact div_ne_zero (mt (h i).mpr hn) hn
  refine ⟨P.param t,P.param_ne ht,?_⟩
  have eq : P.diagonal (P.param t) (P.read x) = P.read y := by
    funext i
    rw [diagonal,P.param_weights ht]
    unfold t
    split
    · next hz => rw [hz,(h i).mp hz,mul_zero]
    · next hn => exact div_mul_cancel₀ _ hn
  have he := P.write_diagonal (P.param_ne ht) (show P.read x ∈ cylinder from hx)
  rw [eq,P.write_read x hx,P.write_read y hy] at he
  exact he.symm

theorem zeros_iff (cov : Covering v) (x y : target v) : sameOrbit x y ↔ zeros x = zeros y := by
  refine ⟨preserves_zeros,fun h => ?_⟩
  obtain ⟨P,hx⟩ := cov x
  have hz (m : lattice v) : x.val m = 0 ↔ y.val m = 0 := Set.ext_iff.mp h m
  have hy : y ∈ P.source := mt (hz P.w).mpr hx
  have hr (b : Std) : P.ratio b x.val = 0 ↔ P.ratio b y.val = 0 := by
    simp only [ratio,div_eq_zero_iff,pow_ne_zero _ (show x.val P.w ≠ 0 from hx),
      pow_ne_zero _ (show y.val P.w ≠ 0 from hy),or_false,hz]
  apply (P.orbit_iff x y hx hy).mpr
  intro k
  fin_cases k
  · exact hr _
  · exact hr _
  · exact hz _

end Patch

/-- Rays on which all surviving monomials pair to zero. -/
def face (x : target v) : Set ι := {k | ∀ m : lattice v, x.val m ≠ 0 → ev (v k) m.val = 0}

namespace Patch
variable [Fintype ι] (P : Patch v)

omit [Fintype ι] in
theorem ne : P.i ≠ P.j := by
  intro e
  have hd := P.hd
  rw [e,show det (v P.j) (v P.j) P.c = 0 by unfold det; ring] at hd
  contradiction

omit [Fintype ι] in
theorem face_subset (x : target v) (hx : x ∈ P.source) : face x ⊆ {P.i,P.j} := by
  intro k hk
  by_contra hn
  simp at hn
  have h := hk P.w hx
  rw [w,ev_cross] at h
  exact (P.hp k hn.1 hn.2).ne' h

theorem vanishes (x : target v) (hx : x ∈ P.source) (m : lattice v) :
    x.val m = 0 ↔ P.read x 0 = 0 ∧ 0 < ev (v P.i) m.val ∨
      P.read x 1 = 0 ∧ 0 < ev (v P.j) m.val := by
  have e := P.write_val (P.read x) hx
  rw [P.write_read x hx] at e
  conv_lhs => rw [e]
  change (P.read x 0 ^ (ev (v P.i) m.val).toNat * P.read x 1 ^ (ev (v P.j) m.val).toNat) *
      P.read x 2 ^ ev P.c m.val = 0 ↔ _
  rw [mul_eq_zero,or_iff_left (zpow_ne_zero _ (show P.read x 2 ≠ 0 from hx)),mul_eq_zero]
  simp

theorem face_i (x : target v) (hx : x ∈ P.source) :
    P.i ∈ face x ↔ P.read x 0 = 0 := by
  constructor
  · intro h
    let b : Std := (1,0,0)
    have he : ev (v P.i) (P.exponent b).val = 1 := by
      have ht := P.exponent_eq b
      rw [P.fw] at ht
      have eq : (P.f (P.exponent b)).1 = 1 := by simp [ht,b]
      change (ev (v P.i) (P.exponent b).val).toNat = 1 at eq
      omega
    have hz : x.val (P.exponent b) = 0 := by
      by_contra hne
      simp [h _ hne] at he
    exact div_eq_zero_iff.mpr (Or.inl hz)
  intro hz m hn
  have hh := m.property P.i
  by_contra he
  exact hn ((P.vanishes x hx m).mpr (Or.inl ⟨hz,lt_of_le_of_ne hh (Ne.symm he)⟩))

theorem face_j (x : target v) (hx : x ∈ P.source) :
    P.j ∈ face x ↔ P.read x 1 = 0 := by
  constructor
  · intro h
    let b : Std := (0,1,0)
    have he : ev (v P.j) (P.exponent b).val = 1 := by
      have ht := P.exponent_eq b
      rw [P.fw] at ht
      have eq : (P.f (P.exponent b)).2.1 = 1 := by simp [ht,b]
      change (ev (v P.j) (P.exponent b).val).toNat = 1 at eq
      omega
    have hz : x.val (P.exponent b) = 0 := by
      by_contra hne
      simp [h _ hne] at he
    exact div_eq_zero_iff.mpr (Or.inl hz)
  intro hz m hn
  have hh := m.property P.j
  by_contra he
  exact hn ((P.vanishes x hx m).mpr (Or.inr ⟨hz,lt_of_le_of_ne hh (Ne.symm he)⟩))

theorem realizes (S : Set ι) (h : S ⊆ {P.i,P.j}) : ∃ x : target v, face x = S := by
  let z : W := ![if P.i ∈ S then 0 else 1, if P.j ∈ S then 0 else 1, 1]
  have hz : z ∈ cylinder := one_ne_zero
  have hx : P.write z ∈ P.source := P.chart.map_target hz
  refine ⟨P.write z,?_⟩
  have ht := P.face_subset _ hx
  ext k
  by_cases hk : k ∈ ({P.i,P.j} : Set ι)
  · rcases hk with rfl | hk
    · rw [P.face_i _ hx,P.read_write _ hz]
      simp [z]
    · have he : k = P.j := hk
      rw [he,P.face_j _ hx,P.read_write _ hz]
      simp [z]
  exact iff_of_false (mt (@ht k) hk) (mt (@h k) hk)

theorem vanishes_iff (cov : Covering v) (x : target v) (m : lattice v) :
    x.val m = 0 ↔ ∃ k ∈ face x, 0 < ev (v k) m.val := by
  obtain ⟨P,hx⟩ := cov x
  constructor
  · rw [P.vanishes x hx m,← P.face_i x hx,← P.face_j x hx]
    rintro (⟨hi,he⟩ | ⟨hj,he⟩)
    · exact ⟨_,hi,he⟩
    · exact ⟨_,hj,he⟩
  rintro ⟨k,hk,he⟩
  by_contra hn
  exact he.ne' (hk _ hn)

theorem classify (cov : Covering v) (x y : target v) : sameOrbit x y ↔ face x = face y := by
  rw [zeros_iff cov]
  constructor
  · intro he
    have hz (a : lattice v) : x.val a ≠ 0 ↔ y.val a ≠ 0 :=
      not_congr (Set.ext_iff.mp he a)
    ext i
    simp only [face,Set.mem_ofPred_eq,hz]
  intro he
  ext a
  simp only [zeros,Set.mem_ofPred_eq,vanishes_iff cov,he]

def labels (n : ι → ι) : Set (Set ι) := {S | ∃ i, S ⊆ {i,n i}}

theorem all_labels (n : ι → ι) (p : ι → Patch v) (hi : ∀ i, (p i).i = i)
    (hj : ∀ i, (p i).j = n i) (hc : ∀ x : target v, ∃ i, x ∈ (p i).source) :
    range (face (v:=v)) = labels n := by
  ext S
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨i,hx⟩ := hc x
    exact ⟨i,by simpa [hi,hj] using (p i).face_subset x hx⟩
  rintro ⟨i,h⟩
  exact (p i).realizes S (by simpa [hi,hj])

theorem pentagon_labels : range (face (v:=PentagonToric.ray)) = labels PentagonToric.nextIndex :=
  all_labels _ Pentagon.patch (fun _ => rfl) (fun _ => rfl)
    (cover_by _ _ (fun _ => rfl) (fun _ => rfl) GoodCone.Pentagon.all_faces)

theorem hexagon_labels : range (face (v:=HexagonToric.ray)) = labels HexagonToric.nextIndex :=
  all_labels _ Hexagon.patch (fun _ => rfl) (fun _ => rfl)
    (cover_by _ _ (fun _ => rfl) (fun _ => rfl) GoodCone.Hexagon.all_faces)

theorem real_support (cov : Covering v) (y : target v) (x : ι → ℂ) (h : y.val = mono v x) :
    face y = {k | x k = 0} := by
  obtain ⟨P,hP⟩ := cov y
  have hs : {k | x k = 0} ⊆ face y := by
    intro k hk m hm
    rw [h] at hm
    exact (mono_ne v x m).mp hm _ hk
  obtain ⟨z,hz⟩ := P.realizes _ (hs.trans (P.face_subset y hP))
  suffices h' : zeros y = zeros z by
    exact ((classify cov y z).mp ((zeros_iff cov y z).mpr h')).trans hz
  ext m
  change y.val m = 0 ↔ z.val m = 0
  rw [h,vanishes_iff cov z m,hz]
  apply not_iff_not.mp
  change mono v x m ≠ 0 ↔ _
  rw [mono_ne]
  simp only [Set.mem_ofPred_eq,not_exists,not_and,not_lt]
  exact forall_congr' fun k => forall_congr' fun _ =>
    ⟨fun e => e.le, fun hle => le_antisymm hle (m.property k)⟩

theorem generic_iff (cov : Covering v) (hv : ∀ k, (v k).2.2 = 1) (x : target v) :
    face x = ∅ ↔ x.val (height v hv) ≠ 0 := by
  rw [Ne,vanishes_iff cov]
  simp [height,ev,hv,Set.eq_empty_iff_forall_notMem]

theorem open_orbit (cov : Covering v) (hv : ∀ k, (v k).2.2 = 1) :
    IsOpen {x : target v | face x = ∅} := by
  simp_rw [generic_iff cov hv]
  exact isOpen_ne_fun ((continuous_apply _).comp continuous_subtype_val) continuous_const

theorem dense_orbit (cov : Covering v) : Dense {x : target v | face x = ∅} := by
  intro x
  obtain ⟨P,hx⟩ := cov x
  have hc : ContinuousAt P.write (P.read x) := P.chart.symm.continuousAt (P.chart.map_source hx)
  have ht := mem_closure_image hc (dense_torus (P.read x))
  rw [P.write_read x hx] at ht
  refine closure_mono ?_ ht
  rintro _ ⟨z,hz,rfl⟩
  rw [Set.mem_ofPred_eq,generic_iff cov P.hv,P.write_val z (hz 2),P.height_character]
  exact mul_ne_zero (hz 0) (hz 1)

end Patch
end PolarVolumes.Analytic
