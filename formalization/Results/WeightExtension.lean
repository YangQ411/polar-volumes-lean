import Results.PathRatio
import Mathlib.Topology.TietzeExtension

noncomputable section
namespace PolarVolumes.Transverse.Weight
open Area GoodCone Label Set
open PentagonToric (Vec)
open scoped ContDiff

lemma extend {K : Set Plane} (hk : IsClosed K) (f : Plane → ℝ) (hf : ContinuousOn f K) :
    ∃ g : Plane → ℝ, Continuous g ∧ ∀ y ∈ K, g y = f y := by
  let φ : C(K, ℝ) := ⟨K.domRestrict f,continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g,hg⟩ := φ.exists_restrict_eq hk
  exact ⟨g,g.continuous,fun y hy => DFunLike.congr_fun hg ⟨y,hy⟩⟩

variable {ι : Type} [Fintype ι] (v : ι → Vec) (F : Fan ι) (z : Plane) (J : Plane → End2)

def M (y : Plane) : End2 := fderiv ℝ (Input.Reference.g v F z) y + J y

def disc (y : Plane) :=
  (expand ((3:ℝ) • J y) (normal F z) (ℓ v z y) Finset.univ.toList).disc

def num (y : Plane) :=
  (expand ((3:ℝ) • J y) (normal F z) (ℓ v z y) Finset.univ.toList).num

omit [Fintype ι] in
theorem J_bound (hk : IsCompact (body v z)) (hc : ∀ y ∈ body v z, ContinuousAt J y) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ body v z, ∀ d : Plane, dot (J y d) d ≤ L * ‖d‖^2 := by
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn (f := J)
    (fun y hy => (hc y hy).continuousWithinAt)
  refine ⟨2*|R|,by positivity,?_⟩
  intro y hy d
  have he : ‖J y d‖ ≤ |R| * ‖d‖ := (J y).le_of_opNorm_le ((hR y hy).trans (le_abs_self _)) _
  have hb := (le_abs_self _).trans (Oscillation.pair_bound (J y d) d)
  apply hb.trans
  rw [pow_two]
  nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg d)]

omit [Fintype ι] in
lemma closed_body : IsClosed (body v z) := by
  rw [show body v z = ⋂ i, {y : Plane | (0:ℝ) ≤ form (v i) (lift z y)} by
    ext y; simp [body,GoodCone.dual]]
  refine isClosed_iInter fun i => isClosed_le continuous_const ?_
  unfold form lift dot
  fun_prop

variable (hv : ∀ a i, form (v i) a = a.1 + dot (F.p i) a.2)
    (hc : ∀ y ∈ body v z, ContinuousAt J y)
    (hd : ∀ y ∈ body v z, 0 < disc v F z J y)

include hv in
lemma spec (y : Plane) (hy : y ∈ interior (body v z)) :
    let D := ∏ i, ℓ v z y i
    num v F z J y = (3*D) • M v F z J y ∧
    disc v F z J y = 9*D*(M v F z J y).det := by
  have e : (∑ i, (ℓ v z y i)⁻¹ • outer (normal F z i)) + (3:ℝ) • J y =
      (3:ℝ) • M v F z J y := by
    rw [M,Input.Reference.matrix v F z hv y hy,smul_add,smul_smul]
    norm_num
  have a (A : End2) : ((3:ℝ) • A).det = 9 * A.det := by
    simp [det_two]
    ring
  rw [num,disc,expand_spec _ _ _ _ (fun i => (signs v F z hv hy i).ne')]
  simp [e,a,smul_smul]
  constructor
  · rw [mul_comm]
  · ring

include hv hd in
theorem det_pos (y : Plane) (hy : y ∈ interior (body v z)) : 0 < (M v F z J y).det := by
  have h := hd y (interior_subset hy)
  rw [(spec v F z J hv y hy).2] at h
  exact pos_of_mul_pos_right h (mul_nonneg (by norm_num)
    (Finset.prod_nonneg fun i _ => (signs v F z hv hy i).le))

include hc in
lemma num_cont (y : Plane) (hy : y ∈ body v z) : ContinuousAt (num v F z J) y ∧ ContinuousAt (disc v F z J) y := by
  have hJ : ContinuousAt (fun x => (3:ℝ) • J x) y := (show ContinuousAt (fun _ : Plane => (3:ℝ)) y from continuousAt_const).smul (hc y hy)
  have hℓ (k : ι) : ContinuousAt (fun x => ℓ v z x k) y := by
    apply Continuous.continuousAt
    unfold ℓ form lift dot
    fun_prop
  exact (recurrence_cont (fun x => (3:ℝ) • J x) (normal F z) (ℓ v z)
    hJ hℓ Finset.univ.toList).2

include hc hd in
lemma quotient (i j : Fin 2) :
    ContinuousOn (fun y => 3 * num v F z J y (Pi.single j 1) i / disc v F z J y) (body v z) := by
  intro y hy
  obtain ⟨u,w⟩ := num_cont v F z J hc y hy
  have a : ContinuousAt (fun x => num v F z J x (Pi.single j 1) i) y :=
    (continuous_apply i).continuousAt.comp (u.clm_apply continuousAt_const)
  exact (((show ContinuousAt (fun _ : Plane => (3:ℝ)) y from continuousAt_const).mul a).div w (hd y hy).ne').continuousWithinAt

include hv hc hd

lemma entry (i j : Fin 2) :
    ∃ e : Plane → ℝ, Continuous e ∧ ∀ y ∈ interior (body v z),
      e y = M v F z J y (Pi.single j 1) i / (M v F z J y).det := by
  obtain ⟨e,c,h⟩ := extend (closed_body v z) _ (quotient v F z J hc hd i j)
  refine ⟨e,c,?_⟩
  intro y hy
  have hD : 0 < ∏ k, ℓ v z y k := Finset.prod_pos fun k _ => signs v F z hv hy k
  have hM := det_pos v F z J hv hd y hy
  rw [h y (interior_subset hy),(spec v F z J hv y hy).1,(spec v F z J hv y hy).2]
  simp only [smul_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem entries :
    ∃ a b c : Plane → ℝ, Continuous a ∧ Continuous b ∧ Continuous c ∧
    ∀ y ∈ interior (body v z), let A := M v F z J y
      a y = A (Pi.single 1 1) 1 / A.det ∧
      b y = -A (Pi.single 1 1) 0 / A.det ∧
      c y = A (Pi.single 0 1) 0 / A.det := by
  obtain ⟨a,ca,ha⟩ := entry v F z J hv hc hd 1 1
  obtain ⟨b,cb,hb⟩ := entry v F z J hv hc hd 0 1
  obtain ⟨c,cc,hc⟩ := entry v F z J hv hc hd 0 0
  exact ⟨a,fun x => -b x,c,ca,cb.neg,cc,fun y hy =>
    ⟨ha y hy,by simp only [hb y hy,neg_div],hc y hy⟩⟩

theorem inverse_entries :
    ∃ a b c : Plane → ℝ, Continuous a ∧ Continuous b ∧ Continuous c ∧
    ∀ y ∈ interior (body v z), let A := LinearMap.toMatrix' (M v F z J y).toLinearMap
      a y = A⁻¹ 0 0 ∧ b y = A⁻¹ 0 1 ∧ c y = A⁻¹ 1 1 := by
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := entries v F z J hv hc hd
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  intro y hy
  obtain ⟨ea,eb,ec⟩ := h y hy
  simp [Matrix.inv_def,Matrix.adjugate_fin_two,Ring.inverse_eq_inv,LinearMap.det_toMatrix',
    LinearMap.toMatrix'_apply,ea,eb,ec,div_eq_mul_inv,mul_comm]

omit hc hd
open Filter Topology

theorem reference_disc [DecidableEq ι] (y : Plane) (hy : y ∈ body v z) :
    disc v F z (fun _ => 0) y = Input.Reference.disc v F z y := by
  have h : y ∈ closure (interior (body v z)) := by
    rw [(convex F v hv z).closure_interior_eq_closure_of_nonempty_interior
      ⟨0,zero_interior F v hv z⟩]
    exact subset_closure hy
  have : (𝓝[interior (body v z)] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h
  have c := (num_cont v F z (fun _ => 0) (fun _ _ => continuousAt_const) y hy).2
  apply tendsto_nhds_unique (c.tendsto.mono_left
    (show 𝓝[interior (body v z)] y ≤ 𝓝 y from nhdsWithin_le_nhds))
  refine ((Input.Reference.disc_continuous v F z).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [disc,Input.Reference.disc_formula _ _ _ x (fun i => (signs v F z hv hx i).ne'),
    cleared _ _ _ (fun i => (signs v F z hv hx i).ne')]
  simp

theorem reference_pos [Nonempty ι] (hz : z ∈ interior F.body)
    (hg : good v F.next) (y : Plane) (hy : y ∈ body v z) :
    0 < disc v F z (fun _ => 0) y := by
  classical
  rw [reference_disc v F z hv y hy]
  exact Input.Reference.disc_pos v F z hz hg y hy

end PolarVolumes.Transverse.Weight

