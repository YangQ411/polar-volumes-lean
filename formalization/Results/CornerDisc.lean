import Results.RegularDual

noncomputable section
namespace PolarVolumes.Transverse.Label
open Area GoodCone Set Filter Topology
open PentagonToric (Vec)
open scoped ContDiff

def diagG (k : Plane → Plane) (t : Plane) : Plane := fun i => 1 + Real.log (t i) + k t i
def unitAxes (i : Fin 2) : Plane := Pi.single i 1
def localDisc (k : Plane → Plane) (t : Plane) : ℝ :=
  (expand (fderiv ℝ k t) unitAxes t [0,1]).disc

lemma disc_cont (k : Plane → Plane) (t : Plane) (hk : ContDiffAt ℝ ∞ k t) :
    ContinuousAt (localDisc k) t := by
  have ha : ContinuousAt (fderiv ℝ k) t := hk.continuousAt_fderiv (by simp)
  have hd : ContinuousAt (fun y => (fderiv ℝ k y).det) t :=
    ContinuousLinearMap.continuous_det.continuousAt.comp ha
  have mix (A : Plane → End2) (B : End2) (h : ContinuousAt A t) :
      ContinuousAt (fun x => crossDet (A x) B) t := by
    have hu (i j : Fin 2) : ContinuousAt (fun x => A x (Pi.single i 1) j) t :=
      (continuous_apply j).continuousAt.comp (h.clm_apply continuousAt_const)
    exact (((((hu 0 0).mul continuousAt_const).add ((hu 1 1).mul continuousAt_const)).sub
      ((hu 1 0).mul continuousAt_const)).sub ((hu 0 1).mul continuousAt_const))
  have ht (i : Fin 2) : ContinuousAt (fun x : Plane => x i) t := (continuous_apply i).continuousAt
  exact ((ht 0).mul (((ht 1).mul hd).add (mix _ _ ha))).add
    (mix _ _ (((ht 1).smul ha).add continuousAt_const))

lemma disc_det (k : Plane → Plane) (t : Plane) (hp : ∀ i, 0 < t i)
    (hk : DifferentiableAt ℝ k t) :
    localDisc k t = t 0 * t 1 * (fderiv ℝ (diagG k) t).det := by
  have aux (i : Fin 2) : HasFDerivAt (fun x : Plane => (1+Real.log (x i)) • unitAxes i)
      ((t i)⁻¹ • outer (unitAxes i)) t := by
    have p : HasFDerivAt (fun x : Plane => x i) (cot (unitAxes i)) t := by
      convert (hasFDerivAt_apply (𝕜 := ℝ) i t) using 1
      ext d
      fin_cases i <;> simp [cot_apply,dot,unitAxes]
    have m := ((p.log (hp i).ne').const_add 1).smul_const (unitAxes i)
    convert m using 1
    ext u j
    simp [outer,mul_assoc]
  have hg : diagG k = fun x => (1+Real.log (x 0)) • unitAxes 0 +
      (1+Real.log (x 1)) • unitAxes 1 + k x := by
    ext x i
    fin_cases i <;> simp [diagG,unitAxes]
  erw [localDisc,expand_spec _ _ _ _ (fun i => (hp i).ne'),hg,
    (((aux 0).add (aux 1)).add hk.hasFDerivAt).fderiv]
  simp

lemma change_det (g k : Plane → Plane) (A B : End2) (q t : Plane)
    (hg : DifferentiableAt ℝ g (q + A t))
    (eq : diagG k =ᶠ[𝓝 t] fun x => B (g (q + A x))) :
    (fderiv ℝ (diagG k) t).det = B.det * (fderiv ℝ g (q + A t)).det * A.det := by
  have h := B.hasFDerivAt.comp t (hg.hasFDerivAt.comp t (A.hasFDerivAt.const_add q))
  erw [eq.fderiv_eq,h.fderiv]
  change (B.toLinearMap.comp ((fderiv ℝ g (q + A t)).toLinearMap.comp A.toLinearMap)).det = _
  rw [LinearMap.det_comp,LinearMap.det_comp,← mul_assoc]


variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}

def rhs (v : ι → Vec) (z : Plane) (h : Plane → ℝ) (k : Plane → Plane) (x : Plane) :=
  Real.exp (dot (k x) x - h x + ∑ i, (ℓ v z x i - 1))

theorem local_identity (hh : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
    {h : Plane → ℝ} {k : Plane → Plane} (hk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (eq : Regular v F z h k)
    (A B : End2) (q : Plane) (b : Plane → Plane) (D : Plane → ℝ)
    (idg : ∀ t, diagG b t = B (G v F z k (q + A t)))
    (fac : ∀ t, ∏ i, ℓ v z (q + A t) i = D t * (t 0 * t 1))
    (t : Plane) (hi : q + A t ∈ interior (body v z))
    (ht : ∀ i, 0 < t i) (hb : DifferentiableAt ℝ b t) :
    D t * localDisc b t = B.det * rhs v z h k (q + A t) * A.det := by
  have e := eq _ (interior_subset hi)
  rw [cleared _ _ _ (fun i => (signs v F z hh hi i).ne'),← dg v F z hh hi (hk _ (interior_subset hi)),
    fac t] at e
  have hd := (smooth_G v F z hh hi (hk _ (interior_subset hi))).differentiableAt (by simp)
  rw [disc_det b t ht hb,change_det _ _ A B q t hd (Eventually.of_forall idg),rhs,← e]
  ring

theorem at_face (hh : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
    {h : Plane → ℝ} {k : Plane → Plane} (hk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (eq : Regular v F z h k)
    (A : Plane ≃L[ℝ] Plane) (B : End2) (q : Plane) (b : Plane → Plane) (D : Plane → ℝ)
    (idg : ∀ t, diagG b t = B (G v F z k (q + A t)))
    (fac : ∀ t, ∏ i, ℓ v z (q + A t) i = D t * (t 0 * t 1))
    (ip : ∀ t, q + A t ∈ interior (body v z) → ∀ i, 0 < t i)
    (diff : ∀ t, q + A t ∈ interior (body v z) → DifferentiableAt ℝ b t)
    (t : Plane) (ht : q + A t ∈ body v z) (hb : ContDiffAt ℝ ∞ b t)
    (hc : ContinuousAt h (q + A t)) (hd : ContinuousAt D t) :
    D t * localDisc b t = B.det * rhs v z h k (q + A t) * A.toContinuousLinearMap.det := by
  let x := q + A t
  let T := fun y => A.symm (y-q)
  have inv (y) : q + A (T y) = y := by simp [T]
  have he : T x = t := by simp [T,x]
  have hm : x ∈ closure (interior (body v z)) := by
    rw [(convex F v hh z).closure_interior_eq_closure_of_nonempty_interior
      ⟨0, zero_interior F v hh z⟩]
    exact subset_closure ht
  let L := 𝓝[interior (body v z)] x
  have : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hm
  have tt : Tendsto T L (𝓝 t) := by
    have c : Continuous T := by unfold T; fun_prop
    rw [← he]
    exact c.continuousAt.continuousWithinAt
  have cr : ContinuousAt (rhs v z h k) x := by
    have ck : ContinuousAt k x := (hk x ht).continuousAt
    change ContinuousAt h x at hc
    have hd' : Continuous (fun y => ∑ i, (ℓ v z y i - 1)) := by
      apply continuous_finsetSum
      intro i _
      simp_rw [affine v F z hh]
      unfold dot
      fun_prop
    have d (i : Fin 2) : ContinuousAt (fun y => k y i * y i) x :=
      ((continuous_apply i).continuousAt.comp ck).mul (continuous_apply i).continuousAt
    exact ((((d 0).add (d 1)).sub hc).add hd'.continuousAt).rexp
  have h1 := (hd.tendsto.comp tt).mul ((disc_cont b t hb).tendsto.comp tt)
  have h2 : Tendsto (fun y => B.det * rhs v z h k y * A.toContinuousLinearMap.det) L
      (𝓝 (B.det * rhs v z h k x * A.toContinuousLinearMap.det)) :=
    (tendsto_const_nhds.mul (cr.tendsto.mono_left nhdsWithin_le_nhds)).mul tendsto_const_nhds
  apply tendsto_nhds_unique h1
  refine h2.congr' ?_
  filter_upwards [show ∀ᶠ y in L, y ∈ interior (body v z) from self_mem_nhdsWithin] with y hy
  have hj : q + A (T y) ∈ interior (body v z) := by rw [inv]; exact hy
  have e := local_identity hh hk eq A.toContinuousLinearMap B q b D idg fac (T y) hj
    (ip _ hj) (diff _ hj)
  simpa [Function.comp_def, inv] using e.symm

#print axioms at_face
end PolarVolumes.Transverse.Label
