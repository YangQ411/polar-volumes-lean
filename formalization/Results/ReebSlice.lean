import Results.GoodCone
import Results.Comparison

noncomputable section
namespace PolarVolumes.ReebSlice
open Area GoodCone Comparison Set MeasureTheory Truncation
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] [Nonempty ι] (F : Fan ι) (v : ι → Vec)

def pairing (b : Fin 3 → ℝ) (u : ℝ × Plane) :=
  b 2*u.1 + b 0*u.2 0 + b 1*u.2 1

def positive (b : Fin 3 → ℝ) : Prop :=
  ∀ u ∈ dual v, u ≠ 0 → 0 < pairing b u

def slice := {b : Fin 3 → ℝ | b 2 = 3 ∧ positive v b}

def cut (b : Fin 3 → ℝ) := {u ∈ dual v | pairing b u ≤ 1/2}

lemma dir_pair (z : Plane) (u : ℝ × Plane) :
    pairing (direction z) u = 3*(u.1+dot z u.2) := by
  simp [direction,pairing,dot]
  ring

variable (hv : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
include hv

omit [Fintype ι] [Nonempty ι] in
lemma dual_bound (u : ℝ × Plane) (hu : u ∈ dual v) (z : Plane) (hz : z ∈ F.body) :
    0 ≤ u.1 + dot z u.2 := by
  have h (i : ι) : dot (F.p i) (-u.2) ≤ u.1 := by
    have h := hu i
    rw [hv] at h
    simp [dot] at h ⊢
    linarith
  have e := F.bounded_on_body h z hz
  simp [dot] at e ⊢
  linarith

theorem positive_iff (z : Plane) : positive v (direction z) ↔ z ∈ interior F.body := by
  constructor
  · intro h
    apply (F.interior_iff _).mpr
    intro i
    let u : ℝ × Plane := (dot (F.p i) (F.u i),-F.u i)
    have hu : u ∈ dual v := by
      intro j
      rw [hv]
      have hs := F.support i j
      simp [u,dot] at hs ⊢
      linarith
    have hn : u ≠ 0 := by
      intro e
      have e' : F.u i = 0 := by simpa [u] using congrArg Prod.snd e
      have hp := F.pos i
      rw [e'] at hp
      simp [wedge] at hp
    have hp := h u hu hn
    rw [dir_pair] at hp
    simp [u,dot,Fan.slack] at hp ⊢
    linarith
  · intro hz u hu hn
    rw [dir_pair]
    apply mul_pos (by norm_num)
    by_cases h : u.2 = 0
    · have hb := dual_bound F v hv u hu z (interior_subset hz)
      refine lt_of_le_of_ne hb ?_
      intro e
      apply hn
      exact Prod.ext (by simpa [h,dot] using e.symm) h
    have hc : Continuous (fun t : ℝ => z - t • u.2) := by fun_prop
    have hnh : {t : ℝ | z - t • u.2 ∈ F.body} ∈ nhds (0:ℝ) :=
      hc.continuousAt (show F.body ∈ nhds (z - (0:ℝ) • u.2) by
        simpa using mem_interior_iff_mem_nhds.mp hz)
    obtain ⟨l,r,⟨hl,hr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnh
    obtain ⟨t,ht,htr⟩ := exists_between hr
    have hb := dual_bound F v hv u hu _ (hs ⟨hl.trans ht,htr⟩)
    have hp : 0 < dot u.2 u.2 := by
      unfold dot
      by_cases e : u.2 0 = 0
      · have he : u.2 1 ≠ 0 := fun e' => h (plane_ext e e')
        nlinarith [sq_pos_of_ne_zero he]
      · nlinarith [sq_pos_of_ne_zero e,sq_nonneg (u.2 1)]
    rw [show dot (z - t • u.2) u.2 = dot z u.2 - t * dot u.2 u.2 by simp [dot]; ring] at hb
    linarith only [hb,mul_pos ht hp]

theorem slice_eq : slice v = direction '' interior F.body := by
  ext b
  constructor
  · rintro ⟨h,hp⟩
    let z : Plane := ![b 0 / 3, b 1 / 3]
    have e : direction z = b := by
      funext i
      fin_cases i <;> simp [direction,z,h] <;> ring
    exact ⟨z,(positive_iff F v hv z).mp (e.symm ▸ hp),e⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨rfl,(positive_iff F v hv z).mpr hz⟩

omit [Fintype ι] [Nonempty ι] in
theorem cut_eq (z : Plane) : cut v (direction z) = metricCut F z := by
  ext u
  simp only [cut,metricCut,dual,mem_ofPred_eq,hv,dir_pair]
  rw [and_comm]
  apply and_congr_left
  intro _
  simp only [dot,Pi.smul_apply,smul_eq_mul]
  constructor <;> intro h <;> linarith

theorem unique_direction (z : Plane) (hz : z ∈ interior F.body)
    (hm : ∀ w ∈ F.body, volume (metricCut F z) ≤ volume (metricCut F w) ∧
      (volume (metricCut F z) = volume (metricCut F w) ↔ w = z)) :
    direction z ∈ slice v ∧ ∀ b ∈ slice v, volume (cut v (direction z)) ≤ volume (cut v b) ∧
      (volume (cut v (direction z)) = volume (cut v b) ↔ b = direction z) := by
  rw [slice_eq F v hv]
  refine ⟨⟨z,hz,rfl⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  rw [cut_eq F v hv,cut_eq F v hv]
  exact ⟨(hm w (interior_subset hw)).1,fun he => congrArg direction
    ((hm w (interior_subset hw)).2.mp he),fun he => by
      rw [← cut_eq F v hv,← cut_eq F v hv,he]⟩

def Minimizes (b : Fin 3 → ℝ) := b ∈ slice v ∧
  ∀ c ∈ slice v, volume (cut v b) ≤ volume (cut v c) ∧
    (volume (cut v b) = volume (cut v c) ↔ c = b)

omit hv in
theorem pentagon :
    ∃ z, Statement PentagonGeometry.fan z 3 11 univ ∧
      Minimizes PentagonToric.ray (direction z) := by
  obtain ⟨z,h⟩ := Comparison.pentagon
  exact ⟨z,h,unique_direction _ _ GoodCone.Pentagon.dual_eq z h.1 h.2.1⟩

omit hv in
theorem hexagon :
    ∃ t ∈ Ioo (0:ℝ) 1, HexagonExact.poly t = 0 ∧
      Statement HexagonFan.fan ![1,3*t] 2 3 Flow.diagonal ∧
      Minimizes HexagonToric.ray ![3,9*t,3] := by
  obtain ⟨t,ht,he,h,_⟩ := Comparison.hexagon
  refine ⟨t,ht,he,h,?_⟩
  have e : direction ![1,3*t] = ![3,9*t,(3:ℝ)] := by
    funext i; fin_cases i <;> simp [direction] <;> ring
  rw [← e]
  exact unique_direction _ _ GoodCone.Hexagon.dual_eq _ h.1 h.2.1


/-- The unit-shell direction rescaled to height three. -/
def initial : Fin 3 → ℝ := fun k =>
  3 / Fintype.card ι * ∑ i, (![ ((v i).1:ℝ), (v i).2.1, (v i).2.2] : Fin 3 → ℝ) k

omit hv in
theorem initial_mem (ht : ∀ i, (v i).2.2 = 1)
    (hs : ∀ u, (∀ i, form (v i) u = 0) → u = 0) : initial v ∈ slice v := by
  constructor
  · simp [initial,ht,Fintype.card_ne_zero]
  intro u hu hn
  have ex : ∃ i, 0 < form (v i) u := by
    by_contra! h
    exact hn (hs _ fun i => le_antisymm (h i) (hu i))
  have hsum := Finset.sum_pos' (s := Finset.univ) (fun i _ => hu i)
    (by obtain ⟨i,hi⟩ := ex; exact ⟨i,Finset.mem_univ _,hi⟩)
  have e : pairing (initial v) u = 3 / Fintype.card ι * ∑ i, form (v i) u := by
    simp [initial,pairing,form,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  rw [e]
  exact mul_pos (by positivity) hsum

omit hv in
theorem initial_pentagon : initial PentagonToric.ray ∈ slice PentagonToric.ray := by
  apply initial_mem _ PentagonToric.height_one
  intro u h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [form,PentagonToric.ray] at h0 h1 h2
  apply Prod.ext
  · exact h0
  · apply plane_ext <;> simp <;> linarith

omit hv in
theorem initial_hexagon : initial HexagonToric.ray ∈ slice HexagonToric.ray := by
  apply initial_mem _ HexagonToric.height_one
  intro u h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [form,HexagonToric.ray] at h0 h1 h2
  apply Prod.ext
  · change u.1 = 0
    linarith
  · apply plane_ext <;> simp <;> linarith

end PolarVolumes.ReebSlice
