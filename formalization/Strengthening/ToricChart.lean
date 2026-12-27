import Strengthening.ToricScale
import Strengthening.GlobalBase

/-! Exact correspondence between a minimizing rational polygon and the
genuine closed-simplex optimizer in its height chart. -/
noncomputable section
namespace Strengthening
open Wach P3A Extremal RoundFour Toric PolarVolumes.Area
open scoped Matrix IntermediateField
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 900000
set_option maxRecDepth 3500

variable {n k : ℕ} [NeZero n] {q : Fin n → Pt ℚ}
  {P : Set Plane} {z : Plane} {b : E 3} {v : ℝ} {A : Mat ℝ}

/-- The area dictionary is used only inside the actual planar hull. -/
structure PolygonChart (P : Set Plane) (q : Fin n → Pt ℚ) : Prop where
  rational : (edgeFrame q).Genuine
  genuine : (edgeFrame (realVertices q)).Genuine
  vertices : Set.range (fun i => ![(realVertices q i).1,(realVertices q i).2] : Fin n → Plane) =
    P.extremePoints ℝ
  inside : ∀ x : Plane, (edgeFrame (realVertices q)).Inside (x 0,x 1) ↔ x ∈ interior P
  area : ∀ x : Plane, x ∈ interior P →
    (edgeFrame (realVertices q)).polarArea (x 0,x 1) = RoundTwo.Minimum.area P x

theorem chart_minimum (c : PolygonChart P q) (hz : Sharp.Cov.minAt P z)
    (hu : ∃! y, Sharp.Cov.minAt P y) :
    let G := edgeFrame (realVertices q)
    G.Inside (z 0,z 1) ∧ IsMinOn G.polarArea {x | G.Inside x} (z 0,z 1) ∧
    ∀ x, G.Inside x → IsMinOn G.polarArea {x | G.Inside x} x → x = (z 0,z 1) := by
  intro G
  refine ⟨(c.inside z).mpr hz.1,?_,?_⟩
  · intro x hx
    let y : Plane := ![x.1,x.2]
    have hy := (c.inside y).mp hx
    change (edgeFrame (realVertices q)).polarArea (z 0,z 1) ≤
      (edgeFrame (realVertices q)).polarArea (y 0,y 1)
    rw [c.area _ hz.1,c.area _ hy]
    exact hz.2 hy
  · intro x hx hm
    let y : Plane := ![x.1,x.2]
    have hy := (c.inside y).mp hx
    have my : Sharp.Cov.minAt P y := by
      refine ⟨hy,fun w hw => ?_⟩
      change RoundTwo.Minimum.area P y ≤ RoundTwo.Minimum.area P w
      rw [← c.area _ hy,← c.area _ hw]
      exact hm ((c.inside w).mpr hw)
    exact congrArg (fun u : Plane => (u 0,u 1)) (hu.unique my hz)

/-- The optimum and both of its normalized fields at every positive real mass.
The rows used in the original determinant cubic are in the effective basis. -/
def ToricOptimum (P : Set Plane) (q : Fin n → Pt ℚ) (z : Plane)
    (b : E 3) (v : ℝ) (A : Mat ℝ) : Prop :=
  let p := realVertices q
  let x := (z 0,z 1)
  let V := RoundTwo.Minimum.area P z
  PolygonChart P q ∧ Sharp.Cov.minAt P z ∧
  0 < v ∧ Matrix.vecMul ![3*z 0,3*z 1,3] A = b ∧
  v = 2*V / (27*|A.det|) ∧
  jointField z = reebField b ∧ ℚ⟮V⟯ = ℚ⟮v⟯ ∧
  ToricScale p x b v A ∧
  ∀ s : ℝ, 0 < s → GlobalResult p s x ∧ FieldResult q s x ∧
    tupleField (fun i => psi p s x i / s) = reebField b ∧
    ℚ⟮F p (psi p s x) / s^3⟯ = ℚ⟮v⟯

def OptimizerFields : Prop :=
  ∀ {m : ℕ} [NeZero m] (q : Fin m → Pt ℚ) (s : ℝ) (x : Pt ℝ),
    let G := edgeFrame (realVertices q)
    G.Genuine → 0 < s → G.Inside x → IsMinOn G.polarArea {y | G.Inside y} x →
    (∀ y, G.Inside y → IsMinOn G.polarArea {y | G.Inside y} y → y = x) →
    FieldResult q s x

theorem optimizer_chart (fields : OptimizerFields) (c : PolygonChart P q)
    (hz : Sharp.Cov.minAt P z) (hu : ∃! y, Sharp.Cov.minAt P y)
    (hA : A.det ≠ 0) (hb : Matrix.vecMul ![3*z 0,3*z 1,3] A = b)
    (hv : v = 2 * RoundTwo.Minimum.area P z / (27*|A.det|))
    (hj : reebField b = jointField z)
    (he : ℚ⟮v⟯ = ℚ⟮RoundTwo.Minimum.area P z⟯) :
    ToricOptimum P q z b v A := by
  let p := realVertices q
  let x := (z 0,z 1)
  obtain ⟨hx,hm,uniq⟩ := chart_minimum c hz hu
  have eq := c.area z hz.1
  have hv' : v = 2 * (edgeFrame p).polarArea x / (27*|A.det|) :=
    hv.trans (by rw [← eq])
  have pos : 0 < v := by
    have ha : 0 < (edgeFrame p).polarArea x := area_positive c.genuine hx
    rw [hv']
    positivity
  have glob (s : ℝ) (hs : 0 < s) := II2_global p s x c.genuine hs hx hm uniq
  have sc := toric_scale p x b v A c.genuine hx hA hb hv'
    (fun s hs => (glob s hs).2.2.2.2.1)
  refine ⟨c,hz,pos,hb,hv,hj.symm,he.symm,sc,fun s hs => ?_⟩
  have h := fields q s x c.genuine hs hx hm uniq
  exact ⟨glob s hs,h,h.1.trans hj.symm,h.2.2.1.trans
    ((congrArg (fun y : ℝ => ℚ⟮y⟯) eq).trans he.symm)⟩

theorem slice_rows {W : Finset (Z 3)} {L : P6.Dual} {a : SliceFrame L}
    {C : Set P6.Dual} (d : SliceData k b v C W L a) (c : PolygonChart (a.body W) q) :
    Set.range (rayRow a.A ∘ realVertices q) = ivec '' (W : Set (Z 3)) := by
  let f := fun x : Plane => rayRow a.A (x 0,x 1)
  let p : Fin n → Plane := fun i => ![(realVertices q i).1,(realVertices q i).2]
  have e : Set.range p = a.sites W := c.vertices.trans d.vertices
  have recov (u : Z 3) (hu : u ∈ W) : f (a.pt (ivec u)) = ivec u := by
    have ee : ![(a.pt (ivec u)) 0,(a.pt (ivec u)) 1,(1:ℝ)] = a.comp (ivec u) := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact ((a.charge _).trans (d.labels u hu)).symm
    unfold f rayRow
    rw [ee,SliceFrame.comp,Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr a.reg),
      Matrix.vecMul_one]
  change Set.range (f ∘ p) = _
  rw [Set.range_comp,e]
  ext x
  constructor
  · rintro ⟨_,⟨⟨u,hu⟩,rfl⟩,rfl⟩
    exact ⟨u,hu,(recov u hu).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,⟨⟨u,hu⟩,rfl⟩,recov u hu⟩

end Strengthening
