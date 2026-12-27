import RoundTwo.Polygon
import Results.Model

noncomputable section
open Set Matrix Filter MeasureTheory
open PolarVolumes.Area PolarVolumes.Incidence
open RoundTwo.Polygon
namespace RoundTwo.Minimum

theorem rational_interior {P : Set Plane} (h : (interior P).Nonempty) :
    ∃ x ∈ interior P, RationalPoint x := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨ε,he,hh⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  choose q hq using fun i => exists_rat_btwn (show z i - ε < z i + ε by linarith)
  refine ⟨fun i => (q i : ℝ),hh ?_,fun i => ⟨q i,rfl⟩⟩
  rw [Metric.mem_ball,dist_pi_lt_iff he]
  intro i
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(hq i).1,(hq i).2]

variable {ι : Type} [Fintype ι] [Nonempty ι] (F : Fan ι)

omit [Fintype ι] [Nonempty ι] in
theorem rational_normal (hp : ∀ i, RationalPoint (F.p i)) {o : Plane}
    (ho : RationalPoint o) (i : ι) : RationalPoint (F.normal i o) := by
  have hr := F.rot i ![1,0]
  have hs := F.rot i ![0,1]
  simp [wedge,dot] at hr hs
  obtain ⟨a,ha⟩ := hp i 0
  obtain ⟨b,hb⟩ := hp i 1
  obtain ⟨c,hc⟩ := hp (F.next i) 0
  obtain ⟨d,hd⟩ := hp (F.next i) 1
  obtain ⟨x,hx⟩ := ho 0
  obtain ⟨y,hy⟩ := ho 1
  have ht : F.u i 0 = F.p (F.next i) 1 - F.p i 1 := by linarith
  let t := (a-x)*(d-b)+(b-y)*(a-c)
  intro j
  fin_cases j
  · refine ⟨t⁻¹ * (d-b),?_⟩
    simp [Fan.normal,Fan.slack,dot,t,ha,hb,hc,hd,hx,hy,ht,hr]
    ring_nf; simp
  · refine ⟨t⁻¹ * (a-c),?_⟩
    simp [Fan.normal,Fan.slack,dot,t,ha,hb,hc,hd,hx,hy,ht,hr]
    ring_nf; simp

theorem strict_chart (o z : Plane) (ho : o ∈ interior F.body) :
    z ∈ interior F.body ↔ ∀ i, 0 < gap (facets F o) i (xy (z-o)) := by
  rw [F.interior_iff]
  apply forall_congr'
  intro i
  rw [normalizedGap F o z ho,lt_div_iff₀ ((F.interior_iff o).mp ho i), zero_mul]

theorem smooth (x : Plane) (hx : x ∈ interior F.body) :
    DifferentiableAt ℝ F.polarArea x := by
  have hd : DifferentiableAt ℝ F.model x := by
    unfold Fan.model
    apply DifferentiableAt.fun_sum
    intro i _
    unfold Fan.term
    have hd : DifferentiableAt ℝ (fun z => F.slack (F.prev i) z * F.slack i z) x := by
      simp only [Fan.slack,dot]
      fun_prop
    have inv := hd.inv (mul_pos ((F.interior_iff _).mp hx (F.prev i))
      ((F.interior_iff _).mp hx i)).ne'
    simp only [div_eq_mul_inv]
    exact inv.const_mul (F.num i)
  exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (isOpen_interior.mem_nhds hx) (fun y hy => (F.model_eq y hy).symm))

theorem positive (x : Plane) (hx : x ∈ interior F.body) : 0 < F.polarArea x := by
  rw [F.area_formula x hx]
  have hs := (F.interior_iff _).mp hx
  exact Finset.sum_pos (fun i _ => div_pos (div_pos (F.pos i) (mul_pos (hs _) (hs _)))
    (by norm_num)) Finset.univ_nonempty

theorem minimum (o : Plane) (ho : o ∈ interior F.body) :
    ∃! z, z ∈ interior F.body ∧ IsMinOn F.polarArea (interior F.body) z ∧
      DifferentiableAt ℝ F.polarArea z ∧ fderiv ℝ F.polarArea z = 0 ∧
      0 < F.polarArea z ∧ critical (cyclic F) (facets F o) (xy (z-o)) := by
  obtain ⟨z,⟨hz,hm⟩,hu⟩ := F.uniqueMinimum ⟨o,ho⟩
  have hloc : IsLocalMin F.polarArea z := hm.isLocalMin (isOpen_interior.mem_nhds hz)
  exact ⟨z,⟨hz,hm,smooth F z hz,hloc.fderiv_eq_zero,positive F z hz,
    (normalizedStationarity F o z ho hz).mp hm⟩,fun y hy => hu y ⟨hy.1,hy.2.1⟩⟩

def area (P : Set Plane) (z : Plane) :=
  (volume {y | ∀ x ∈ P, dot (x-z) y ≤ 1}).toReal

theorem shift (P : Set Plane) (v z : Plane) :
    area ((fun x => x + v) '' P) (z+v) = area P z := by
  simp only [area,Set.forall_mem_image,add_sub_add_right_eq_sub]

theorem shift_min (P : Set Plane) (v z : Plane) :
    IsMinOn (area ((fun x => x + v) '' P)) (interior ((fun x => x + v) '' P)) (z+v) ↔
    IsMinOn (area P) (interior P) z := by
  have eq : interior ((fun x => x + v) '' P) = (fun x => x + v) '' (interior P) :=
    ((Homeomorph.addRight v).image_interior P).symm
  rw [eq]
  constructor
  · intro h x hx
    have ht : area ((fun x => x + v) '' P) (z+v) ≤ area ((fun x => x + v) '' P) (x+v) :=
      h (mem_image_of_mem (fun x => x+v) hx)
    rw [shift,shift] at ht
    exact ht
  · rintro h _ ⟨x,hx,rfl⟩
    change area ((fun x => x + v) '' P) (z+v) ≤ area ((fun x => x + v) '' P) (x+v)
    rw [shift,shift]
    exact h hx

end RoundTwo.Minimum
