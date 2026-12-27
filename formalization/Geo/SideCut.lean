import Geo.Side
noncomputable section
open P2B P3A P3 Set Module Topology Filter
open scoped ContDiff Manifold
namespace Geo.SectionSide
open Extend
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4000
abbrev D := ℝ × ℂ
abbrev model := tmodel.prod 𝓘(ℝ,D)
structure Axis where
  a : ℝ
  c : ℝ
  t : ℝ
  nz : a^2+c^2 ≠ 0
namespace Axis
variable (u : Axis)
def energy (z : ℂ) := (z.re^2 + z.im^2)/2
theorem value (z : ℂ) : energy z = ‖z‖^2/2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,energy];ring
def read (x : E 2) (e : ℝ) := u.t * e + u.a * x 0 + u.c * x 1
def height (z : sideDisk) := u.read z.1 (energy z.2)
def lower (z : sideDisk) : D := (-u.c * z.1 0 + u.a * z.1 1,z.2)
def raise (v : D) : sideDisk :=
  let w := 1/2 - u.t * energy v.2
  (fun i => if i = 0 then (u.a*w-u.c*v.1)/(u.a^2+u.c^2)
            else (u.c*w+u.a*v.1)/(u.a^2+u.c^2),v.2)
theorem smoothRaise : ContDiff ℝ ∞ u.raise := by
  have he : ContDiff ℝ ∞ energy := by
    change ContDiff ℝ ∞ (fun z : ℂ => ((Complex.reCLM z)^2+(Complex.imCLM z)^2)/2)
    fun_prop
  unfold raise
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    split_ifs <;> fun_prop
  · exact contDiff_snd
theorem smoothLower : ContDiff ℝ ∞ u.lower := by unfold lower;fun_prop
theorem level (z : D) : u.height (u.raise z) = 1/2 := by
  have h := u.nz
  simp [height,raise,read]
  field_simp;ring
theorem left (z : D) : u.lower (u.raise z) = z := by
  have h := u.nz
  refine Prod.ext ?_ rfl
  simp [lower,raise]
  field_simp;ring
theorem right {z : sideDisk} (h : u.height z = 1/2) : u.raise (u.lower z) = z := by
  have hn := u.nz
  refine Prod.ext ?_ rfl
  funext j
  unfold height read at h
  rw [one_div] at h
  fin_cases j <;> simp [lower,raise] <;> rw [←h] <;> field_simp <;> ring

def up (z : K2 × D) : K2 × sideDisk := (z.1,u.raise z.2)
def down (z : K2 × sideDisk) : K2 × D := (z.1,u.lower z.2)
theorem smoothUp : ContMDiff model Extend.sideModel ∞ u.up :=
  contMDiff_fst.prodMk (u.smoothRaise.contMDiff.comp contMDiff_snd)
theorem smoothDown : ContMDiff Extend.sideModel model ∞ u.down :=
  contMDiff_fst.prodMk (u.smoothLower.contMDiff.comp contMDiff_snd)
end Axis

theorem axis {H : Subgroup T} {K : Submodule ℝ (E 3)} (B : SideSplit H K) (b : E 3)
    (v : P6.Dual) (hv : v b = 1/2) (he : v (ivec (B.U (1,0))) = 0) :
    ∃ u : Axis, ∀ x : P6.Dual, x b = u.read (along B x) (x (ivec (B.U (1,0)))) := by
  obtain ⟨⟨t,w⟩,rfl⟩ := B.A.surjective b
  have law (x : P6.Dual) : x (B.A (t,w)) = t * x (ivec (B.U (1,0))) +
      w 0 * along B x 0 + w 1 * along B x 1 := by
    have e (j : Fin 2) : B.A (0,Pi.single j 1) = ivec (B.U (0,coordZ j)) := by
      have hm : ivec (coordZ j) = Pi.single j 1 := by
        funext k; simp [ivec,coordZ,Pi.single_apply]
      simpa only [Int.cast_zero,hm] using B.lattice_eq 0 (coordZ j)
    rw [B.real_eq]
    simp only [along,e,map_add,map_smul,smul_eq_mul]
  have hn : w 0^2+w 1^2 ≠ 0 := by
    intro h
    have hz : w 0 = 0 := by nlinarith [sq_nonneg (w 1)]
    have hy : w 1 = 0 := by nlinarith [sq_nonneg (w 0)]
    rw [law,he,hz,hy] at hv
    norm_num at hv
  exact ⟨⟨_,_,t,hn⟩,law⟩
end Geo.SectionSide
#print axioms Geo.SectionSide.axis
