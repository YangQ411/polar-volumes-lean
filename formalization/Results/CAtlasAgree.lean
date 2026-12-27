import Results.RealizeJet
import Results.InteriorGlue
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization
open PentagonToric (Vec)
open scoped Topology
set_option synthInstance.maxSize 12000
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 950000
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {z : Plane}
  {A : Cover I Z4 Plane} {α : ℝ} {m : Model.L (body v z) ℝ} {f : I → Z4 → ℝ}

theorem Genuine.agree (h : Genuine v z A) (hc : ∀ i, ContinuousOn (f i) (A.U i))
    (he : ∀ i, f i =ᵐ[volume.restrict (A.U i)] ⇑m ∘ A.proj i)
    (x y : A.Site) (hxy : A.point x = A.point y) : f x.i x.x = f y.i y.x := by
  obtain ⟨s,hs,a,ha,pa⟩ := h.1 x.i
  obtain ⟨t,ht,b,hb,pb⟩ := h.1 y.i
  have hx := x.hx
  have hy := y.hx
  have cx := hc x.i
  have cy := hc y.i
  have ex := he x.i
  have ey := he y.i
  rw [ha] at hx cx ex
  rw [hb] at hy cy ey
  rw [pa] at ex
  rw [pb] at ey
  rw [Cover.point,Cover.point,pa,pb] at hxy
  exact Sobolev.compatible hs ht (Patch.sector_eq v z a.patch s a.corner_in)
    (Patch.sector_eq v z b.patch t b.corner_in) cx cy ex ey hx hy hxy

theorem Genuine.match_mass [Finite I] (h : Genuine v z A) (k : A.TwoSpace α)
    (hc : ∀ i, ContinuousOn (f i) (A.U i))
    (he : ∀ i, f i =ᵐ[volume.restrict (A.U i)] ⇑m ∘ A.proj i)
    (hk : ∀ x : A.Site, k.val.1.val.val.1 x = f x.i x.x) :
    jetValue k =ᵐ[volume.restrict (body v z)] ⇑m := by
  let D (i : I) := A.proj i '' A.U i
  have heq : body v z = ⋃ i, D i := by
    rw [← h.2]
    ext q
    constructor
    · rintro ⟨x,rfl⟩
      exact mem_iUnion.mpr ⟨x.i,x.x,x.hx,rfl⟩
    · intro hq
      obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hq
      exact ⟨⟨i,x,hx⟩,rfl⟩
  apply ae_mono (Measure.restrict_mono (le_of_eq heq) le_rfl)
  apply (ae_restrict_iUnion_iff D _).mpr
  intro i
  obtain ⟨s,hs,a,ha,pa⟩ := h.1 i
  have cx := hc i
  have ex := he i
  rw [ha] at cx ex
  rw [pa] at ex
  have hx := (Sobolev.descend (T:=a.T) (q₀:=a.q₀) hs cx ex).2
  have hd : D i = s ∩ sector a.T a.q₀ := by
    unfold D
    rw [ha,pa,image_preimage_eq_inter_range,lift_onto_sector]
  rw [hd]
  filter_upwards [hx,ae_restrict_mem (hs.measurableSet.inter (sector_measurable a.T a.q₀))] with q hq hmem
  let w := Sobolev.sectionRoot a.T a.q₀ q
  have ew : liftPoint a.T a.q₀ w = q := Sobolev.lift_sectionRoot hmem.2
  have hw : w ∈ A.U i := by rw [ha,mem_preimage,ew];exact hmem.1
  let x : A.Site := ⟨i,w,hw⟩
  have xe : A.point x = q := by change A.proj i w = q;rw [pa,ew]
  have e : jetValue k (A.point x) = f i w := (descend_site (A.inclusion α k) x).trans (hk x)
  rw [xe] at e
  exact e.trans hq

#print axioms Genuine.agree
#print axioms Genuine.match_mass
end PolarVolumes.LocalLift