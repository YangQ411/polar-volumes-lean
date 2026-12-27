import Geo.Unit
import Geo.GlobalWalls

noncomputable section
open P2B P3A P3 P6 Set Filter Topology Module
open scoped Manifold ContDiff
namespace Geo

variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
  {b : E 3} {m : Y → P6.Dual} {y : Y}

structure Germ (m : Y → P6.Dual) (b : E 3) (y : Y) where
  U : Set Y
  mem : y ∈ U
  chart : TauCeti.IsConvexChart m U
  orbit : ∀ x ∈ U, U ∩ m ⁻¹' {m x} = range (fun g : T => g • x)
  W : Finset (Z 3)
  O : Set P6.Dual
  opened : IsOpen O
  region : m '' U = O ∩ Geo.slice b W
  active : ∀ n ∈ W, Primitive n ∧ m y (ivec n) = 0 ∧
    ∃ z ∈ U, m z ≠ m y ∧ m z (ivec n) = 0

theorem collect (g : ∀ y, Nonempty (Germ m b y)) : AllCharts m ∧ WallCharts m b := by
  constructor <;> intro y <;> obtain ⟨j⟩ := g y
  · exact ⟨j.U,j.mem,j.chart,j.orbit⟩
  · exact ⟨j.U,j.O,j.W,j.mem,j.chart.1,j.opened,j.region,j.active⟩

variable {H : Subgroup T} {K : Submodule ℝ (E 3)} (B : Splitting H K)
def cornerTest (B : Splitting H K) (μ : Y → P6.Dual) (x : Y) :=
  (μ x (ivec (B.U (0,coordZ 0))), μ x (ivec (B.U (0,coordZ 1))))

theorem cornerGerm (hb : b ∉ K) (level : ∀ x, m x b = 1/2) {a : ℝ}
    (c : P6.Chart (fun (t : T) x => t • x) (cornerTest B m) a)
    (hy : y ∈ c.e.source) (hz : cornerTest B m y = 0) :
    ∃ g : Germ m b y, g.U = c.e.source ∧ g.W =
      {B.U (0,coordZ 0),B.U (0,coordZ 1)} := by
  classical
  let n := fun i => B.U (0,coordZ i)
  let W : Finset (Z 3) := {n 0,n 1}
  let O : Set P6.Dual := {v | v (ivec (n 0)) < a ∧ v (ivec (n 1)) < a}
  have op (i : Fin 2) : IsOpen {v : P6.Dual | v (ivec (n i)) < a} :=
    isOpen_lt (continuous_id.clm_apply continuous_const) continuous_const
  have ho : IsOpen O := (op 0).inter (op 1)
  have hdu := c.dual B b hb m (fun x _ => Prod.ext (level x) rfl)
  have reg : m '' c.e.source = O ∩ Geo.slice b W := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨⟨hp,hq⟩,hr,hs⟩ := c.mem_box hx
      exact ⟨⟨hq,hs⟩,level x,by
        intro z h
        simp only [W,Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl
        · exact hp
        · exact hr⟩
    · rintro ⟨⟨ha,hb'⟩,hv,h⟩
      have hmem : (v (ivec (n 0)),v (ivec (n 1))) ∈ P6.box a :=
        ⟨⟨h _ (by simp [W]),ha⟩,h _ (by simp [W]),hb'⟩
      rw [← c.image_eq] at hmem
      obtain ⟨z,hz',he⟩ := hmem
      exact ⟨z,hz',evaluations_injective B b hb (Prod.ext ((level z).trans hv.symm) he)⟩

  refine ⟨⟨_,hy,hdu.1,hdu.2,W,O,ho,reg,?_⟩,rfl,rfl⟩
  have h0 : m y (ivec (n 0)) = 0 := congrArg Prod.fst hz
  have h1 : m y (ivec (n 1)) = 0 := congrArg Prod.snd hz
  have pos := c.pos
  have hw : a / 2 ∈ Ico (0:ℝ) a := ⟨by linarith,by linarith⟩
  have hw0 : (0:ℝ) ∈ Ico (0:ℝ) a := ⟨le_rfl,pos⟩
  intro z h
  simp only [W,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · have hmem : (0,a/2) ∈ P6.box a := ⟨hw0,hw⟩
    rw [← c.image_eq] at hmem
    obtain ⟨x,hx,hg⟩ := hmem
    refine ⟨(B.axis_primitive 0).1,h0,x,hx,?_,congrArg Prod.fst hg⟩
    intro hh
    have H : m x (ivec (n 1)) = a/2 := congrArg Prod.snd hg
    rw [hh,h1] at H
    linarith
  · have hmem : (a/2,0) ∈ P6.box a := ⟨hw,hw0⟩
    rw [← c.image_eq] at hmem
    obtain ⟨x,hx,hg⟩ := hmem
    refine ⟨(B.axis_primitive 1).1,h1,x,hx,?_,congrArg Prod.snd hg⟩
    intro hh
    have H : m x (ivec (n 0)) = a/2 := congrArg Prod.fst hg
    rw [hh,h0] at H
    linarith
end Geo
#print axioms Geo.cornerGerm
