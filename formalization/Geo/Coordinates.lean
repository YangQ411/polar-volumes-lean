import Geo.ExtendNormal
noncomputable section
open P2B P3A P3 Set Filter Topology Module
namespace Geo
def coords (v : P6.Dual) : E 3 := fun i => v (Pi.single i 1)
theorem coordinates_cont : Continuous coords :=
  continuous_pi fun _ => continuous_id.clm_apply continuous_const
theorem coordinates_ext : Function.Injective coords := by
  intro x y h
  ext u
  have eq : u = ∑ i, u i • Pi.single i (1:ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [eq,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul];exact congrArg (u i • ·) (congrFun h i)
variable {H : Subgroup T} {K : Submodule ℝ (E 3)} (B : SideSplit H K)
def along (v : P6.Dual) : E 2 := fun i => v (B.A (0,Pi.single i 1))
theorem along_cont : Continuous (along B) :=
  continuous_pi fun _ => continuous_id.clm_apply continuous_const
theorem along_ext {x y : P6.Dual} (h : along B x = along B y)
    (e : x (ivec (B.U (1,0))) = y (ivec (B.U (1,0)))) : x = y := by
  have hc (i : Fin 2) : x (ivec (B.U (0,coordZ i))) = y (ivec (B.U (0,coordZ i))) := by
    have he : B.A (0,Pi.single i 1) = ivec (B.U (0,coordZ i)) := by
      have hm : ivec (coordZ i) = Pi.single i 1 := by
        funext j
        simp [ivec,coordZ,Pi.single_apply]
      simpa only [Int.cast_zero,hm] using B.lattice_eq 0 (coordZ i)
    rw [← he]
    exact congrFun h i
  ext u
  obtain ⟨⟨t,z⟩,rfl⟩ := B.A.surjective u
  simp only [B.real_eq,map_add,map_smul,e,hc]
end Geo
