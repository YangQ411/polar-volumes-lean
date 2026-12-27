import Geo.ExtendAll

noncomputable section
open P3 P3A P2B Set Filter Topology Module
open scoped Manifold ContDiff
namespace Geo.Extend
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000

variable {X V D : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  {d : Base X V} {b : E 3} {M : X → P6.Dual} {r : X → ℝ}
  {e : OpenPartialHomeomorph X V}

def readout (M : X → P6.Dual) (e : OpenPartialHomeomorph X V)
    (L : D →L[ℝ] V) (j : E n →ₗ[ℝ] E 3) (y : D) : E n :=
  fun i => M (disk L e y) (j (Pi.single i 1))

theorem readout_smooth (q : Reps d b M e) (L : D →L[ℝ] V) (j : E n →ₗ[ℝ] E 3)
    {U : Set D} (hm : MapsTo L U e.target) :
    ContDiffOn ℝ ∞ (readout M e L j) U :=
  contDiffOn_pi.mpr (fun i => (q.primitive (j (Pi.single i 1))).comp L.contDiff.contDiffOn hm)

theorem readout_deriv (q : Reps d b M e) (L : D →L[ℝ] V) (j : E n →ₗ[ℝ] E 3)
    (h : (0:V) ∈ e.target) (z : D) (i : Fin n) :
    fderiv ℝ (readout M e L j) 0 z i =
      -q.form 0 (d.v (j (Pi.single i 1))) (L z) := by
  let φ := fun i : Fin n => (-q.form 0 (d.v (j (Pi.single i 1)))).comp L
  have hd : HasFDerivAt (readout M e L j) (ContinuousLinearMap.pi φ) 0 := by
    apply hasFDerivAt_pi.mpr
    intro i
    let u := j (Pi.single i 1)
    have hd := ((q.data _ h).localMoment u u).2.2.1
    rw [q.point,q.omega,q.base] at hd
    have he : HasFDerivAt (fun y => M (e.symm y) u) (-q.form 0 (d.v u)) (L 0) := by
      rw [map_zero]
      exact hd.congr_of_eventuallyEq (q.eval _ h u).symm
    exact he.comp 0 L.hasFDerivAt
  rw [hd.fderiv]
  rfl

theorem readout_pair (q : Reps d b M e) (L : D →L[ℝ] V) (j : E n →ₗ[ℝ] E 3)
    (h : (0:V) ∈ e.target) (z : D) (y : E n)
    (hz : L z = (-Complex.I) • d.v (j y)) (i : Fin n) :
    fderiv ℝ (readout M e L j) 0 z i =
      (q.data 0 h).G (d.v (j (Pi.single i 1))) (d.v (j y)) := by
  have ht := (q.data 0 h).compat (d.v (j (Pi.single i 1))) ((q.data 0 h).J (d.v (j y)))
  rw [q.point,q.omega,(q.data 0 h).iso] at ht
  rw [readout_deriv q L j h,hz,neg_smul,← q.complex h,map_neg,neg_neg,ht]

theorem readout_kernel (q : Reps d b M e) (L : D →L[ℝ] V) (j : E n →ₗ[ℝ] E 3)
    (h : (0:V) ∈ e.target) (z : D) (y : E n)
    (hz : L z = (-Complex.I) • d.v (j y))
    (he : fderiv ℝ (readout M e L j) 0 z = 0) : d.v (j y) = 0 := by
  let A := ((q.data 0 h).G.flip (d.v (j y))).toLinearMap.comp (d.v.comp j)
  have ha : A = 0 := by
    apply LinearMap.pi_ext
    intro i x
    have hi : A (Pi.single i 1) = 0 := (readout_pair q L j h z y hz i).symm.trans
      (congrFun he i)
    rw [show Pi.single i x = x • (Pi.single i 1 : E n) by
      funext k; by_cases hk : k = i <;> simp [hk],map_smul,hi,smul_zero]
    rfl
  by_contra hy
  exact ((q.data 0 h).positive _ hy).ne' (DFunLike.congr_fun ha y)

def freeRead (q : RawFree d) (M : X → P6.Dual) : E 3 → E 3 :=
  readout M q.e (slice q.F) LinearMap.id

def sectionLie {H : Subgroup T} {K : Submodule ℝ (E 3)} (B : SideSplit H K) :
    E 2 →ₗ[ℝ] E 3 := B.A.toLinearMap.comp (LinearMap.inr ℝ ℝ _)

def sideRead (q : RawSide d) (M : X → P6.Dual) : sideDisk → E 2 :=
  readout M q.e (slice q.F) (sectionLie q.B)

def sideChange (q : RawSide d) (M : X → P6.Dual) (c : sideDisk → ℝ)
    (z : sideDisk) : sideDisk := (sideRead q M z,Real.sqrt (c z) • z.2)

theorem free_slice (q : RawFree d) (y : E 3) :
    slice q.F y = (-Complex.I) • d.v ((LinearMap.id : E 3 →ₗ[ℝ] E 3) y) := by
  rw [slice_eq,q.formula,map_zero,zero_add]
  rfl

theorem side_slice (q : RawSide d) (y : E 2) :
    slice q.F (y,0) = (-Complex.I) • d.v (sectionLie q.B y) := by
  rw [slice_eq,q.formula,show q.B.A (0,0) = 0 from map_zero q.B.A,
    map_zero,zero_add,map_zero,Submodule.coe_zero,add_zero]
  rfl

theorem free_read_injective (q : RawFree d) (a : Reps d b M q.e) :
    Function.Injective (fderiv ℝ (freeRead q M) 0) := by
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (freeRead q M) 0).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  have h0 : (0:V) ∈ q.e.target := q.good.zero ▸ q.e.map_source q.good.mem
  have h := readout_kernel a _ _ h0 y y (free_slice q y) hy
  have he := q.F.injective (show q.F (0,y) = q.F (0,0) by
    rw [← slice_eq,free_slice,h,smul_zero]
    exact (map_zero q.F).symm)
  exact congrArg Prod.snd he

theorem side_read_kernel (q : RawSide d) (a : Reps d b M q.e) (y : E 2)
    (hy : fderiv ℝ (sideRead q M) 0 (y,0) = 0) : y = 0 := by
  have h0 : (0:V) ∈ q.e.target := q.good.zero ▸ q.e.map_source q.good.mem
  have h := readout_kernel a _ _ h0 (y,0) y (side_slice q y) hy
  have he := q.F.injective (show q.F (0,y,0) = q.F (0,0,0) by
    rw [← slice_eq,side_slice,h,smul_zero]
    exact (map_zero q.F).symm)
  exact congrArg (fun w => w.2.1) he

end Geo.Extend
#print axioms Geo.Extend.readout_pair
#print axioms Geo.Extend.free_read_injective
#print axioms Geo.Extend.side_read_kernel
