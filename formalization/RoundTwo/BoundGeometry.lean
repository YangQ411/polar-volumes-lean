import RoundTwo.CData
import RoundTwo.ClearingModel
import RoundTwo.CyclicSpecialization
import RoundTwo.Geometry

noncomputable section
namespace RoundTwo.Bound
open MvPolynomial PolarVolumes.Area PolarVolumes.Incidence RoundTwo.Polygon

variable {n : ℕ}

/-- Specialize coefficients, set Z to one, then evaluate the two real coordinates. -/
def point (x : ℝ × ℝ) : MvPolynomial (Fin 3) ℚ →+* ℝ :=
  (Clearing.atPair x).comp (Cyclic.Zchart.comp (MvPolynomial.map (algebraMap ℚ ℝ)))

theorem point_Z (x : ℝ × ℝ) : point x (X 2) = 1 := by
  simp [point, Cyclic.Zchart]

theorem point_C (x : ℝ × ℝ) (q : ℚ) : point x (C q) = (q : ℝ) := by
  simp [point, Cyclic.Zchart, Clearing.atPair]

structure Stationary (P : CData n) (x : ℝ × ℝ) (v : ℝ) : Prop where
  den : point x P.D ≠ 0
  num : point x P.N ≠ 0
  xpos : point x (P.F 0) = 0
  ypos : point x (P.F 1) = 0
  scalar : point x P.N = point x P.D * v
  pos : 0 < v

theorem transport {v : Fin n → Plane} (hi : Function.Injective v)
    (h : ∀ i, Edge v i (finRotate n i)) (hn : 3 ≤ n) [NeZero n]
    (b z : Plane) (hb : b ∈ interior (fan hi (finRotate n) h (by simpa)).body)
    (hr : ∀ i, RationalPoint (v i)) (hq : RationalPoint b)
    (hz : z ∈ interior (fan hi (finRotate n) h (by simpa)).body)
    (hm : IsMinOn (fan hi (finRotate n) h (by simpa)).polarArea
      (interior (fan hi (finRotate n) h (by simpa)).body) z) :
    ∃ P : CData n, Cyclic.specialize P.a (algebraMap ℚ ℝ) =
        facets (fan hi (finRotate n) h (by simpa)) b ∧
      Stationary P (xy (z-b)) ((fan hi (finRotate n) h (by simpa)).polarArea z) := by
  let T := fan hi (finRotate n) h (by simpa)
  obtain ⟨a,ha⟩ := (Geometry.normalize T hr b hb hq).1
  have ea : Cyclic.specialize a (algebraMap ℚ ℝ) = facets T b := by
    funext i
    exact Prod.ext (by simpa [Cyclic.specialize] using (ha i).1)
      (by simpa [Cyclic.specialize] using (ha i).2)
  have ha₁ (i) : 0 < Cyclic.det (a i) (a (finRotate n i)) := by
    have H := Lines.adjacent hi h (by simpa) b hb i
    change 0 < Cyclic.det (facets T b i) (facets T b (finRotate n i)) at H
    rw [← ea] at H
    simp only [Cyclic.det, Cyclic.specialize, show ∀ t : ℚ, algebraMap ℚ ℝ t = (t : ℝ) from fun _ => rfl] at H
    unfold Cyclic.det
    apply (Rat.cast_pos (K := ℝ)).mp
    push_cast
    exact H
  have ha₂ (i j k) (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) :
      Cyclic.tri (a i) (a j) (a k) ≠ 0 := by
    have H := Lines.general hi h (by simpa) b hb ij ki kj
    change Cyclic.tri (facets T b i) (facets T b j) (facets T b k) ≠ 0 at H
    rw [← ea] at H
    simp only [Cyclic.tri, Cyclic.det, Cyclic.specialize, show ∀ t : ℚ, algebraMap ℚ ℝ t = (t : ℝ) from fun _ => rfl] at H
    unfold Cyclic.tri Cyclic.det
    intro he
    apply H
    have h' := congrArg (fun q : ℚ => (q : ℝ)) he
    push_cast at h'
    exact h'
  let P : CData n := ⟨a,hn,ha₁,ha₂⟩
  refine ⟨P,ea,?_⟩
  have ec : cyclic T = P.σ := Equiv.ext (fun _ => rfl)
  obtain ⟨_,hnz,hd,hf,hv⟩ := Clearing.minimum_value P.apex T b z hb hz hm
  rw [ec] at hnz hf hv
  let x := xy (z-b)
  have d : point x P.D = Clearing.atPair x (Cyclic.D (facets T b)) := by
    change Clearing.atPair x (Cyclic.Zchart (MvPolynomial.map (algebraMap ℚ ℝ) (Cyclic.Dh a))) = _
    rw [Cyclic.map_Dh, ea, Cyclic.Zchart_Dh]
  have u : point x P.N = Clearing.atPair x (Cyclic.N P.σ (facets T b) P.apex) := by
    change Clearing.atPair x (Cyclic.Zchart (MvPolynomial.map (algebraMap ℚ ℝ) (Cyclic.Nh P.σ a P.apex))) = _
    rw [Cyclic.map_Nh, ea]; rfl
  have f (j : Fin 2) : point x (P.F j.castSucc) = 0 := by
    change Clearing.atPair x (Cyclic.Zchart
      (MvPolynomial.map (algebraMap ℚ ℝ) (Cyclic.Fh P.σ a P.apex j.castSucc))) = 0
    rw [Cyclic.map_Fh, ea, Cyclic.Zchart_Fh]
    exact hf j
  refine ⟨d ▸ hd,u ▸ hnz,f 0,f 1,?_,Minimum.positive T z hz⟩
  change point x P.N = point x P.D * T.polarArea z
  rw [u,d,hv,Clearing.value,Ring.inverse_eq_inv,← mul_assoc,mul_inv_cancel₀ hd,one_mul]

theorem geometric {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hd : (interior (convexHull ℝ s)).Nonempty) (hn : 3 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ)) :
    (∃! z, z ∈ interior (convexHull ℝ s) ∧
      IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z) ∧
    ∀ z ∈ interior (convexHull ℝ s),
      IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z →
      ∀ b ∈ interior (convexHull ℝ s), RationalPoint b →
        ∃ P : CData n, Stationary P (xy (z-b)) (Minimum.area (convexHull ℝ s) z) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨v,hi,h,hr,hb,_⟩ := realize hs hq hn count
  let T := fan hi (finRotate n) h (by simpa)
  change T.body = _ at hb
  rw [← hb] at hd ⊢
  refine ⟨T.uniqueMinimum hd,?_⟩
  intro z hz hm b ho hq'
  obtain ⟨P,_,hp⟩ := transport hi h hn b z ho hr hq' hz hm
  exact ⟨P,hp⟩

end RoundTwo.Bound
