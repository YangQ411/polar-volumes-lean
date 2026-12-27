import Results.BoundaryData
import Results.BoundarySmooth

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Input Set Matrix MeasureTheory Filter
open scoped ContDiff MatrixOrder Topology
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {T : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane} {i j : ι} {D : Set Plane}

variable (P : Patch v z T q₀ i j D)
    {k : Plane → Plane} (dk : ∀ q ∈ body v z, ContDiffAt ℝ ∞ k q)

open Label
def scale (v : ι → Vec) (z : Plane) (T : Plane ≃ₗ[ℝ] Plane) (i j : ι) (q : Plane) :=
  81 * (∏ l ∈ rest i j, ℓ v z q l) * (linearPart T).det ^ 2

theorem scale_cont : Continuous (scale v z T i j) := by
  unfold scale ℓ GoodCone.form lift dot
  fun_prop

include hv P dk in
set_option maxHeartbeats 800000 in
theorem Patch.disc_interior (w : Polar) (hw : y w ∈ D) (ha : ∀ l, 0 < y w l) :
    Weight.disc v F z (fderiv ℝ k) (liftPoint T q₀ w) =
    scale v z T i j (liftPoint T q₀ w) *
    (block (L w) (remainder v F z T q₀ i j k (y w))).det := by
  let q := liftPoint T q₀ w
  have hq : q ∈ interior (body v z) := P.inside hv hw ha
  have hn : (diagonal (y w)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_pos fun l _ => ha l).ne'
  have eh := undoCorner T (dualMatrix (Weight.grad v F z k) q)
  rw [show q = fromCorner T q₀ (y w) from rfl,
    corrected_split v F z hv T q₀ i j P.distinct P.matchLabels k dk _ hq] at eh
  have ed := congrArg Matrix.det eh
  rw [dualMatrix,Weight.hessian v F z k hv dk (fromCorner T q₀ (y w)) hq,LinearMap.det_toMatrix',
    Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at ed
  have eℓ (a) : ℓ v z q a = 3 * Residual.labels v z q a := rfl
  have ep : (∏ a, ℓ v z q a) = (3 * y w 0) * ((3 * y w 1) * ∏ l ∈ rest i j, ℓ v z q l) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← Finset.mul_prod_erase _ _
      (Finset.mem_erase.mpr ⟨P.distinct.symm, Finset.mem_univ j⟩)]
    have hi : Residual.labels v z q i = y w 0 := (P.incident (y w)).1
    have hj : Residual.labels v z q j = y w 1 := (P.incident (y w)).2
    rw [eℓ i,eℓ j,hi,hj]
    rfl
  change Weight.disc v F z (fderiv ℝ k) q = scale v z T i j q * _
  rw [(Weight.spec v F z (fderiv ℝ k) hv q hq).2,ep,
    block_det_interior _ _ (L_mul_transpose w) hn,Matrix.det_diagonal,Fin.prod_univ_two,
    scale]
  have ed' : (Weight.M v F z (fderiv ℝ k) q).det = (linearPart T).det *
      ((diagonal (y w))⁻¹ + remainder v F z T q₀ i j k (y w)).det * (linearPart T).det := ed
  rw [ed']
  unfold q
  ring

include hv P dk in
theorem Patch.disc_axes
    (hd : ∀ q ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) q)
    (w : Polar) (hw : y w ∈ D) :
    Weight.disc v F z (fderiv ℝ k) (liftPoint T q₀ w) =
    scale v z T i j (liftPoint T q₀ w) *
    (block (L w) (remainder v F z T q₀ i j k (y w))).det := by
  let q := liftPoint T q₀ w
  have hq : q ∈ body v z := P.mem ⟨hw,y_quadrant w⟩
  obtain ⟨u,hu,hu'⟩ := approach_axes w
  have ht := (y_smooth.continuous.tendsto w).comp hu
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), y (u t) ∈ D := ht.eventually (P.domain.eventually_mem hw)
  have hy : Tendsto (fun t => y (u t)) (𝓝[>] (0 : ℝ)) (𝓝[D ∩ quadrant] (y w)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, hn.mono fun _ h => ⟨h,y_quadrant _⟩⟩
  have hp : Tendsto (fun t => liftPoint T q₀ (u t)) (𝓝[>] (0 : ℝ)) (𝓝 q) :=
    (fromCorner_smooth.continuous.tendsto _).comp ht
  have hs := ((P.cont dk F _ ⟨hw,y_quadrant _⟩).tendsto.comp hy)
  have hb : Continuous (fun p : Polar × Mat₂ => (block (L p.1) p.2).det) := by
    have hl := L_continuous.comp (continuous_fst (Y := Mat₂))
    exact Continuous.matrix_det
      (continuous_const.add ((hl.matrix_transpose.matrix_mul continuous_snd).matrix_mul hl))
  have hd' := ((PolyCore.inv_smooth v F z k (dk _ hq) (hd _ hq)).1.continuousAt.tendsto.comp hp)
  have hm := (scale_cont (v:=v) (z:=z) (T:=T) (i:=i) (j:=j)).tendsto q
  have hc := (hm.comp hp).mul ((hb.tendsto _).comp (hu.prodMk_nhds hs))
  refine tendsto_nhds_unique hd' (hc.congr' ?_)
  filter_upwards [hn,self_mem_nhdsWithin] with t ht' ht0
  exact (P.disc_interior hv dk _ ht' (hu' t ht0)).symm

#print axioms Patch.disc_interior
#print axioms Patch.disc_axes
end PolarVolumes.LocalLift
