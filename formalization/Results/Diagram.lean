import Results.Punctured
import Results.ReebSlice
import Results.FanExtreme

noncomputable section
namespace PolarVolumes.Diagram
open Set Area GoodCone Reduction ReebSlice
open PentagonToric (Vec det)
variable {ι : Type} [Fintype ι] [Nonempty ι] (F : Fan ι) (v : ι → Vec)

/-- The positive hull of the lifted polygon. Last coordinate is height. -/
def cone := {b : Plane × ℝ | ∃ h : ℝ, 0 ≤ h ∧ ∃ z ∈ F.body, b = (h • z,h)}

omit [Fintype ι] [Nonempty ι] in
theorem pointed (b : Plane × ℝ) (h : b ∈ cone F) (k : -b ∈ cone F) : b = 0 := by
  obtain ⟨a,ha,z,_,rfl⟩ := h
  obtain ⟨c,hc,w,_,e⟩ := k
  have : -a = c := congrArg Prod.snd e
  have ea : a = 0 := by linarith
  simp [ea]

omit [Fintype ι] [Nonempty ι] in
theorem section_one (z : Plane) : (z,1) ∈ cone F ↔ z ∈ F.body := by
  constructor
  · rintro ⟨h,_,w,hw,e⟩
    have : 1 = h := congrArg Prod.snd e
    subst h
    simpa [show z = (1:ℝ) • w from congrArg Prod.fst e] using hw
  · exact fun h => ⟨1,one_pos.le,z,h,by simp⟩

omit [Fintype ι] [Nonempty ι] in
theorem dual_exact (hv : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2) (u : ℝ × Plane) :
    u ∈ dual v ↔ ∀ b ∈ cone F, 0 ≤ b.2*u.1 + dot b.1 u.2 := by
  constructor
  · intro hu
    rintro _ ⟨a,ha,z,hz,rfl⟩
    have hp := mul_nonneg ha (dual_bound F v hv u hu z hz)
    simp [dot] at hp ⊢
    linarith
  · intro h i
    rw [hv]
    have hi : F.p i ∈ F.body := subset_convexHull ℝ _ (mem_range_self i)
    simpa using h (F.p i,1) ((section_one F _).mpr hi)

omit [Nonempty ι] in
theorem kernel_path (s : Splitting v) : PathConnectedSpace ↥(β v).ker := by
  let r : Phase ι → ↥(β v).ker := fun a => ⟨a - s.lift (β v a) + s.lift 0,by
    rw [AddMonoidHom.mem_ker,map_add,map_sub,s.proj,s.proj,sub_self,zero_add]⟩
  have hc : Continuous r := Continuous.subtype_mk
    ((continuous_id.sub (s.cont.comp (β_cont v))).add continuous_const) _
  have hs : Function.Surjective r := by
    intro a
    refine ⟨a.val,Subtype.ext ?_⟩
    change a.val - s.lift (β v a.val) + s.lift 0 = a.val
    rw [AddMonoidHom.mem_ker.mp a.property,sub_add_cancel]
  exact hs.pathConnectedSpace hc

omit [Fintype ι] [Nonempty ι] in
theorem row_form (u : ℝ × Plane) : (fun i => form (v i) u) ∈ rowSpace v := by
  have h (k : Fin 3) : (fun i => (rays v i k : ℝ)) ∈ rowSpace v :=
    Submodule.subset_span (mem_range_self k)
  have e := (rowSpace v).add_mem ((rowSpace v).add_mem
    ((rowSpace v).smul_mem u.1 (h 2)) ((rowSpace v).smul_mem (u.2 0) (h 0)))
    ((rowSpace v).smul_mem (u.2 1) (h 1))
  convert e using 1
  funext i
  simp [form,rays]

/-- Ordinary torus moment coordinates with the factor one half. -/
def momentRel (x : ι → ℂ) (u : ℝ × Plane) : Prop :=
  ∀ i, squared x i / 2 = form (v i) u

omit [Fintype ι] [Nonempty ι] in
theorem moment_image (hs : ∀ u, (∀ i, form (v i) u = 0) → u = 0) (u : ℝ × Plane) :
    (∃ x ∈ coneShell v, momentRel v x u) ↔ u ∈ dual v ∧ u ≠ 0 := by
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨fun i => ?_,?_⟩
    · rw [← h i]
      exact div_nonneg (sq_nonneg _) (by norm_num)
    · rintro rfl
      apply hx.2
      funext i
      have he := h i
      simp [squared,form] at he
      simpa using he
  · rintro ⟨hu,hn⟩
    let x : ι → ℂ := fun i => (Real.sqrt (2 * form (v i) u) : ℂ)
    have he : squared x = (2:ℝ) • fun i => form (v i) u := by
      funext i
      simp only [squared,x,Complex.norm_real,Real.norm_eq_abs,sq_abs,Pi.smul_apply,smul_eq_mul,Real.sq_sqrt (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (hu i))]
    refine ⟨x,⟨?_,?_⟩,?_⟩
    · rw [he]
      exact (rowSpace v).smul_mem _ (row_form v u)
    · intro h
      apply hn
      apply hs
      intro i
      rw [h] at he
      have e := congrFun he i
      simp [squared] at e
      exact e
    · intro i
      rw [he]
      simp

omit [Fintype ι] [Nonempty ι] in
theorem has_moment (x : coneShell v) : ∃ u, momentRel v x.val u := by
  obtain ⟨u,hu⟩ := row_coordinates v (squared x.val) x.property.1
  refine ⟨((2:ℝ)⁻¹ • u),fun i => ?_⟩
  rw [hu]
  simp [form]
  ring

variable [DecidableEq ι]
def LatticeCone (next : ι → ι) (s : Splitting v) : Prop :=
  (∀ i, F.p i = ![((v i).1:ℝ),((v i).2.1:ℝ)] ∧ (v i).2.2 = 1) ∧
  (∀ i (d : ℤ), d ∣ (v i).1 → d ∣ (v i).2.1 → d ∣ (v i).2.2 → IsUnit d) ∧
  F.body.extremePoints ℝ = range F.p ∧ Function.Injective F.p ∧
  (interior F.body).Nonempty ∧
  (∀ b ∈ cone F, -b ∈ cone F → b = 0) ∧
  (∀ z, (z,1) ∈ cone F ↔ z ∈ F.body) ∧
  (∀ u, u ∈ dual v ↔ ∀ b ∈ cone F, 0 ≤ b.2*u.1 + dot b.1 u.2) ∧
  (∃ i j k, Function.Bijective (combine (v i) (v j) (v k))) ∧
  (∀ i j, if j = i ∨ j = next i then det (v i) (v (next i)) (v j) = 0
    else 0 < det (v i) (v (next i)) (v j)) ∧
  good v next ∧
  (∀ i, ∃ w, det (v i) (v (next i)) w = 1) ∧
  (∀ u, (∃ x ∈ coneShell v, momentRel v x u) ↔ u ∈ dual v ∧ u ≠ 0) ∧
  (∀ x : coneShell v, ∃ u, momentRel v x.val u) ∧
  Function.Surjective (β v) ∧ PathConnectedSpace ↥(β v).ker ∧
  (∀ (x : shell v) (a : (β v).ker), a +ᵥ x = x → a = 0) ∧
  LinkProperties v s ∧ initial v ∈ slice v ∧
  (∀ x y : coneShell v, coneProjection v x = coneProjection v y ↔
    ∃ a : (β v).ker, ∀ i, (AddCircle.toCircle (a.val i) : ℂ) * y.val i = x.val i)


namespace P
open PentagonToric
theorem separates (u : ℝ × Plane) (h : ∀ i, form (ray i) u = 0) : u = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [form,ray] at h0 h1 h2
  apply Prod.ext
  · exact h0
  · apply plane_ext <;> simp <;> linarith

theorem data : LatticeCone PentagonGeometry.fan ray nextIndex Reduction.pentagon := by
  let F := PentagonGeometry.fan
  refine ⟨?_,?_,F.extreme,F.inj,PentagonGeometry.nonempty,pointed F,section_one F,
    dual_exact F ray GoodCone.Pentagon.dual_eq,
    ⟨0,1,2,GoodCone.Pentagon.spans⟩,supports, GoodCone.Pentagon.all_faces,
    fun i => ⟨completion i,adjacent_basis_det i⟩,moment_image ray separates,has_moment ray,
    fun t => ⟨_,Reduction.pentagon.proj t⟩,kernel_path ray Reduction.pentagon,
    pentagon_free,pentagon_properties,initial_pentagon,projection_fibres ray⟩
  · intro i
    exact ⟨PentagonGeometry.integer_coordinates i,height_one i⟩
  · intro i d _ _ h
    rw [height_one] at h
    exact isUnit_of_dvd_one h
end P

namespace H
open HexagonToric
theorem separates (u : ℝ × Plane) (h : ∀ i, form (ray i) u = 0) : u = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [form,ray] at h0 h1 h2
  apply Prod.ext
  · change u.1 = 0
    linarith
  · apply plane_ext <;> simp <;> linarith

theorem data : LatticeCone HexagonFan.fan ray nextIndex Reduction.hexagon := by
  let F := HexagonFan.fan
  refine ⟨?_,?_,F.extreme,F.inj,HexagonExact.polygonData.2.2.2.1,pointed F,section_one F,
    dual_exact F ray GoodCone.Hexagon.dual_eq,
    ⟨0,1,2,GoodCone.Hexagon.spans⟩,supports,GoodCone.Hexagon.all_faces,
    fun i => ⟨completion i,adjacent_basis_det i⟩,moment_image ray separates,has_moment ray,
    fun t => ⟨_,Reduction.hexagon.proj t⟩,kernel_path ray Reduction.hexagon,
    hexagon_free,hexagon_properties,initial_hexagon,projection_fibres ray⟩
  · intro i
    refine ⟨?_,height_one i⟩
    fin_cases i <;> norm_num [HexagonFan.fan,HexagonFan.vertex,ray]
  · intro i d _ _ h
    rw [height_one] at h
    exact isUnit_of_dvd_one h
end H

end PolarVolumes.Diagram
