import Extremal.Results
import Toric.Frame

/-! Reeb fields on the original geometric domain with the actual moment cone. -/
noncomputable section
namespace Toric
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set Geo Geo.Forward Geo.Transport P2B P3A Extremal RoundFour
open PolarVolumes.Reduction.Patch (Coord)
open scoped IntermediateField Real
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 900000
set_option maxRecDepth 3500

/-- Same data as Geo.Forward.Eligible. Record the normalized volume and the
image of the canonical moment map with its apex restored, retaining b. -/
def Competitor (k : ℕ) (b : E 3) (v : ℝ) (C : Set P6.Dual) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : MeasurableSpace M)
    (_ : ChartedSpace Coord M) (J : Type) (D : J → OpenPartialHomeomorph M Coord)
    (g : J → P2Q.Field) (ξ : J → Domain → Domain) (η : J → P2Q.Form)
    (a : C(Reduction.T,C(M,M))) (ν : Measure M)
    (h : Link k D g ξ η a b ν) (d : RealData D g ξ a),
    (∀ i p, p ∈ Fwd.Warp.region (Vol.chart D i).target → Fwd.Warp.RicciFlat (d.conn i) p) ∧
    v = (ν univ).toReal / π^3 ∧ C = insert 0 (range (h.μ d))

variable {k : ℕ} {b : E 3} {v : ℝ} {C : Set P6.Dual}

theorem of_eligible {M J : Type} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace Coord M] {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
    {ν : Measure M} {a : C(Reduction.T,C(M,M))}
    {ξ : J → Domain → Domain} {η : J → P2Q.Form} (he : Eligible k D g ξ η a b ν) :
    ∃ S, Competitor k b ((ν univ).toReal / π^3) S := by
  obtain ⟨h,d,hf⟩ := he
  exact ⟨_,M,_,_,_,J,D,g,ξ,η,a,ν,h,d,hf,rfl,rfl⟩

theorem realized_iff (k : ℕ) (v : ℝ) :
    Realized k v ↔ ∃ b C, Competitor k b v C := by
  constructor
  · rintro ⟨M,tm,mm,cm,J,D,g,ξ,η,a,b,ν,h,rfl⟩
    exact ⟨b,of_eligible h⟩
  · rintro ⟨b,C,M,tm,mm,cm,J,D,g,ξ,η,a,ν,h,d,hf,hv,_⟩
    exact ⟨M,tm,mm,cm,J,D,g,ξ,η,a,b,ν,⟨h,d,hf⟩,hv⟩

/-- The geometric, arithmetic and minimizing data in a single height frame. -/
structure SliceData (k : ℕ) (b : E 3) (v : ℝ) (C : Set P6.Dual)
    (W : Finset (Z 3)) (L : P6.Dual) (a : SliceFrame L) : Prop where
  image : C = {w | Geo.positive W w}
  reeb : ∀ w ∈ C, w ≠ 0 → 0 < w b
  nonempty : W.Nonempty
  height : L b = 3
  labels : ∀ u ∈ W, L (ivec u) = 1
  lower : 3 ≤ W.card
  upper : W.card ≤ k+3
  vertices : (a.body W).extremePoints ℝ = a.sites W
  count : Nonempty (Fin W.card ≃ (a.body W).extremePoints ℝ)
  interior_pt : (3:ℝ)⁻¹ • a.pt b ∈ interior (a.body W)
  minimum : IsMinOn (RoundTwo.Minimum.area (a.body W)) (interior (a.body W)) ((3:ℝ)⁻¹ • a.pt b)
  positive : 0 < (2 / (27 * |a.Q.det|) : ℚ)
  volume : v = ((2 / (27 * |a.Q.det|) : ℚ) : ℝ) *
    RoundTwo.Minimum.area (a.body W) ((3:ℝ)⁻¹ • a.pt b)
  field : reebField b = jointField ((3:ℝ)⁻¹ • a.pt b)

theorem Competitor.slice (hc : Competitor k b v C) :
    ∃ W L a, SliceData k b v C W L a := by
  obtain ⟨M,tm,mm,cm,J,D,g,ξ,η,t,ν,h,d,hf,rfl,rfl⟩ := hc
  let _ := h.action
  let _ := h.coneAction
  let _ := h.count
  let _ : BorelSpace M := ⟨h.volume.borel_eq⟩
  obtain ⟨W,H⟩ := (linkReduction h d).1
  obtain ⟨L,hb,hl,hd⟩ := Extremal.height h d hf H
  have hm : Measurable (coords ∘ h.μ d) := (coordinates_cont.comp H.cont).measurable
  have hp : Pushed (Mass.cm ν) (h.μ d) W := pushforward h d W H
  have hr := Extremal.minimum h d H hd
  have G := H.out.link.toPolyhedral
  obtain ⟨a⟩ := make_frame G hl
  let z := (3:ℝ)⁻¹ • a.pt b
  have hz := a.reeb_interior G hl hb
  have hD : a.Q.det ≠ 0 := by
    intro he
    apply a.reg
    change a.A.det = 0
    rw [a.rationalDet,he]
    norm_num
  have hq : 0 < (2 / (27 * |a.Q.det|) : ℚ) := by positivity
  have ez := a.cap_formula G hl hm hp z hz
  rw [show a.dir z = b from a.reconstruct hb] at ez
  refine ⟨W,L,a,H.out.image,?_,G.nonempty,hb,hl,(three G).1,Extremal.topology h d H,
    a.vertices G hl,a.count G hl,hz,?_,hq,by rw [← hr.1]; exact ez,slice_field a b hb⟩
  · rw [H.out.image, ← G.cone]
    exact G.reeb
  · intro x hx
    have le := hr.2 (a.dir x) (a.inside hx hl) (a.charge_dir x)
    have lt : 0 < ((2 / (27 * |a.Q.det|) : ℚ) : ℝ) := by exact_mod_cast hq
    apply le_of_mul_le_mul_left _ lt
    change _ * RoundTwo.Minimum.area (a.body W) z ≤ _ * RoundTwo.Minimum.area (a.body W) x
    rw [← ez,← a.cap_formula G hl hm hp x hx]
    gcongr

theorem Competitor.frame (h : Competitor k b v C) :
    ∃ (W : Finset (Z 3)) (L : P6.Dual) (a : SliceFrame L),
      C = {w | Geo.positive W w} ∧ W.Nonempty ∧ L b = 3 ∧
      (∀ u ∈ W, L (ivec u) = 1) ∧ reebField b = jointField ((3:ℝ)⁻¹ • a.pt b) := by
  obtain ⟨W,L,a,d⟩ := h.slice
  exact ⟨W,L,a,d.image,d.nonempty,d.height,d.labels,d.field⟩

theorem Competitor.positive (h : Competitor k b v C) : ∀ w ∈ C, w ≠ 0 → 0 < w b := by
  obtain ⟨_,_,_,d⟩ := h.slice
  exact d.reeb

theorem Competitor.bound (h : Competitor k b v C) :
    FiniteDimensional ℚ (reebField b) ∧ (∀ i, IsAlgebraic ℚ (b i)) ∧
    ℚ⟮v⟯ ≤ reebField b ∧ Module.finrank ℚ ℚ⟮v⟯ ≤ Module.finrank ℚ (reebField b) ∧
    Module.finrank ℚ (reebField b) ≤ 2*k^2+k+1 ∧
    (Module.finrank ℚ ℚ⟮v⟯ = 2*k^2+k+1 → ℚ⟮v⟯ = reebField b) := by
  obtain ⟨W,L,a,d⟩ := h.slice
  let z := (3:ℝ)⁻¹ • a.pt b
  let V := RoundTwo.Minimum.area (a.body W) z
  have e : ℚ⟮v⟯ = ℚ⟮V⟯ := by
    rw [d.volume]
    exact (RoundTwo.Transfer.rescale V _ d.positive.ne').1.symm
  obtain ⟨hf,hi,lo,up,eq⟩ := point_degree a.sites_finite a.sites_rat
    ⟨z,d.interior_pt⟩ d.lower d.count z d.interior_pt d.minimum
  have hk : W.card - 3 ≤ k := by have := d.upper; omega
  have budget_le : RoundTwo.budget W.card ≤ 2*k^2+k+1 := by unfold RoundTwo.budget; gcongr
  have ha : ∀ i, IsAlgebraic ℚ (b i) :=
    fun i => isAlg_of_mem (K := reebField b) (by rwa [d.field]) (coord_mem b i)
  rw [d.field,e]
  refine ⟨hf,ha,hi,lo,up.trans budget_le,?_⟩
  intro hv
  exact eq (le_antisymm (lo.trans up) (budget_le.trans hv.ge))

def reebDegrees (k : ℕ) : Set ℕ :=
  {r | ∃ b v C, Competitor k b v C ∧ Module.finrank ℚ (reebField b) = r}

theorem volume_attainment (k : ℕ) :
    ∃ b v C, Competitor k b v C ∧ Module.finrank ℚ ℚ⟮v⟯ = 2*k^2+k+1 := by
  obtain ⟨M,tm,mm,cm,J,D,g,ξ,η,t,b,ν,h,_,_,_,_,_,_,he⟩ := Geo.witness k
  obtain ⟨C,hc⟩ := of_eligible h
  exact ⟨b,_,C,hc,he⟩

/-- Universal field comparison, basis independence and attained sharpness. -/
theorem reeb_maximum (k : ℕ) :
    (∀ v, Realized k v ↔ ∃ b C, Competitor k b v C) ∧
    (∀ b (U V : Mat ℤ), U * V = 1 →
      reebField (Matrix.vecMul b ((Int.castRingHom ℝ).mapMatrix U)) = reebField b) ∧
    (∀ b v C, Competitor k b v C →
      FiniteDimensional ℚ (reebField b) ∧ (∀ i, IsAlgebraic ℚ (b i)) ∧
      ℚ⟮v⟯ ≤ reebField b ∧ Module.finrank ℚ ℚ⟮v⟯ ≤ Module.finrank ℚ (reebField b) ∧
      Module.finrank ℚ (reebField b) ≤ 2*k^2+k+1 ∧
      (Module.finrank ℚ ℚ⟮v⟯ = 2*k^2+k+1 → ℚ⟮v⟯ = reebField b)) ∧
    IsGreatest (reebDegrees k) (2*k^2+k+1) ∧
    ∃ b v C, Competitor k b v C ∧ Module.finrank ℚ ℚ⟮v⟯ = 2*k^2+k+1 ∧
      Module.finrank ℚ (reebField b) = 2*k^2+k+1 ∧ ℚ⟮v⟯ = reebField b := by
  obtain ⟨b,v,C,h,hv⟩ := volume_attainment k
  have he := h.bound.2.2.2.2.2 hv
  have hb : Module.finrank ℚ (reebField b) = 2*k^2+k+1 := by rw [← he,hv]
  refine ⟨realized_iff k,integral_basis,fun _ _ _ => Competitor.bound,
    ⟨⟨b,v,C,h,hb⟩,?_⟩,⟨b,v,C,h,hv,hb,he⟩⟩
  rintro r ⟨_,_,_,hc,rfl⟩
  exact hc.bound.2.2.2.2.1

end Toric
