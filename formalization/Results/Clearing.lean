import Results.Ellipticity

noncomputable section
namespace PolarVolumes.Transverse.Label
open Area GoodCone Set Filter Topology
open PentagonToric (Vec)
open scoped ContDiff

abbrev End2 := Plane →L[ℝ] Plane

def crossDet (A B : End2) :=
  let e : Plane := Pi.single 0 1
  let f : Plane := Pi.single 1 1
  A e 0 * B f 1 + A f 1 * B e 0 - A f 0 * B e 1 - A e 1 * B f 0

def outer (a : Plane) : End2 := (cot a).smulRight a

lemma det_two (A : End2) : A.det =
    A (Pi.single 0 1) 0 * A (Pi.single 1 1) 1 - A (Pi.single 1 1) 0 * A (Pi.single 0 1) 1 := by
  have h := LinearMap.det_toMatrix' A.toLinearMap
  rw [Matrix.det_fin_two] at h
  simp only [LinearMap.toMatrix'_apply] at h
  exact h.symm

lemma update (A : End2) (a : Plane) (c d : ℝ) (hc : c ≠ 0) :
    c * d * (c⁻¹ • outer a + A).det = c * (d * A.det) + crossDet (d • A) (outer a) := by
  simp [det_two,crossDet,outer,cot_apply,dot]
  field_simp
  ring

variable {ι : Type}
structure State where
  den : ℝ
  num : End2
  disc : ℝ

/-- Polynomial recursion with no singular divisions, including at corners. -/
def expand (J : End2) (a : ι → Plane) (c : ι → ℝ) : List ι → State
  | [] => ⟨1, J, J.det⟩
  | i :: is =>
    let S := expand J a c is
    ⟨c i*S.den, c i • S.num + S.den • outer (a i),
      c i*S.disc + crossDet S.num (outer (a i))⟩

lemma expand_spec (J : End2) (a : ι → Plane) (c : ι → ℝ) (l : List ι) (hc : ∀ i, c i ≠ 0) :
    let D := (l.map c).prod
    let M := (l.map (fun i => (c i)⁻¹ • outer (a i))).sum + J
    expand J a c l = ⟨D, D • M, D*M.det⟩ := by
  induction l with
  | nil => simp [expand]
  | cons i l ih =>
    simp only [expand,ih,List.map_cons,List.prod_cons,List.sum_cons,add_assoc]
    congr 1
    · rw [smul_add (c i * _),smul_smul (c i * _),mul_comm (c i),mul_assoc,mul_inv_cancel₀ (hc i),mul_one,mul_smul,smul_comm,add_comm]
    · exact (update _ _ _ _ (hc i)).symm

variable [Fintype ι]
theorem cleared (J : End2) (a : ι → Plane) (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) :
    (expand J a c Finset.univ.toList).disc =
    (∏ i, c i) * ((∑ i, (c i)⁻¹ • outer (a i)) + J).det := by
  rw [expand_spec J a c _ hc]
  simp
#print axioms cleared
end PolarVolumes.Transverse.Label
