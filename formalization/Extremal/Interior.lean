import Extremal.Vertices
noncomputable section
open Set MeasureTheory PolarVolumes.Area RoundTwo P3A P2B Geo Module Matrix
open scoped ENNReal Real Matrix
namespace Extremal
set_option maxHeartbeats 1700000
set_option maxRecDepth 2400
variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
  {m : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}

namespace SliceFrame
variable {L : P6.Dual} (a : SliceFrame L)

theorem onto : Function.Surjective a.moment := by
  rintro ⟨x,t⟩
  refine ⟨dual (a.A⁻¹.mulVec ![x 0,x 1,t]),?_⟩
  simp only [moment,coords_dual,mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr a.reg),one_mulVec]
  exact Prod.ext (by apply plane_ext <;> rfl) rfl

theorem inside {x : Plane} (hx : x ∈ interior (a.body W))
    (hl : ∀ n ∈ W, L (ivec n) = 1) (v : P6.Dual) (hv : positive W v) (hne : v ≠ 0) :
    0 < v (a.dir x) := by
  have hn : a.moment v ≠ 0 := by
    intro e
    apply hne
    ext u
    rw [a.value,e]
    simp [dot]
  rw [a.eval_dir]
  exact mul_pos (by norm_num) (FC.positive hx ((a.mem_cone hl v).mpr hv) hn)

theorem closed_mem {x : Plane} (hl : ∀ n ∈ W, L (ivec n) = 1)
    (hp : ∀ v, positive W v → 0 ≤ v (a.dir x)) : x ∈ a.body W := by
  by_contra hn
  obtain ⟨f,t,ht,htz⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (a.sites_finite.isClosed_convexHull ℝ) hn
  let y : Plane := ![f ![1,0], f ![0,1]]
  have repr (v : Plane) : f v = dot v y := by
    have hw : v = v 0 • (![1,0] : Plane) + v 1 • (![0,1] : Plane) := by
      apply plane_ext <;> simp
    calc
      _ = f (v 0 • (![1,0] : Plane) + v 1 • (![0,1] : Plane)) := congrArg f hw
      _ = _ := by rw [map_add,map_smul,map_smul]; rfl
  obtain ⟨v,hv⟩ := a.onto (y,-t)
  have he (u : Plane) : FC.height u (a.moment v) = f u + -t := by
    rw [hv,repr];rfl
  have hc : a.moment v ∈ FC.cone (a.body W) := by
    intro u hu
    rw [he]
    linarith [htz u hu]
  have h := hp v ((a.mem_cone hl v).mp hc)
  rw [a.eval_dir,he] at h
  linarith

theorem reeb_interior (g : Polyhedral m b W) (hl : ∀ n ∈ W, L (ivec n) = 1)
    (hb : L b = 3) : (3:ℝ)⁻¹ • a.pt b ∈ interior (a.body W) := by
  let x := (3:ℝ)⁻¹ • a.pt b
  have hd : Continuous a.dir := by
    unfold dir vecMul dotProduct
    apply continuous_pi
    intro i
    simp only [Fin.sum_univ_succ]
    simp
    fun_prop
  have op : IsOpen {p : Plane × P6.Dual | 0 < p.2 (a.dir p.1)} :=
    isOpen_lt continuous_const (continuous_snd.clm_apply (hd.comp continuous_fst))
  have sub : {x} ×ˢ range m ⊆ {p : Plane × P6.Dual | 0 < p.2 (a.dir p.1)} := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    change u = x at hu
    change v ∈ range m at hv
    rw [g.normalized] at hv
    change 0 < v (a.dir u)
    rw [hu,show a.dir x = b from a.reconstruct hb,hv.1]
    norm_num
  obtain ⟨U,V,hU,_,h1,h2,h3⟩ := generalized_tube_lemma isCompact_singleton g.link.compact op sub
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds (h1 (mem_singleton x))) ?_)
  intro z hz
  apply a.closed_mem hl
  intro v hv
  change v ∈ {w | positive W w} at hv
  rw [← g.cone] at hv
  obtain ⟨t,ht,y,hy,rfl⟩ := hv
  exact mul_nonneg ht (le_of_lt (show 0 < y (a.dir z) from h3 (a:=(z,y)) ⟨hz,h2 hy⟩))

end SliceFrame
end Extremal