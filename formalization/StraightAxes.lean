import Straight
import Axes
import TubeIFT

/-! P5. From the Hamiltonian calculations on two planes to the same
smooth tube and convex cone chart, then to the smooth normalized link. -/
set_option autoImplicit false
noncomputable section
open Set Function Topology P4
open scoped Manifold ContDiff

namespace P5

variable {μ : D → P6.Values} {R : ℝ}

/-- Both factor calculations use the same disk, by a simultaneous shrink. -/
theorem both_factors (hR : 0 < R)
    (hlevel : radial μ P4.center = 1/2)
    (hder : fderiv ℝ (radial μ) P4.center (1,0) = 1)
    (hsm : ContDiffOn ℝ ∞ (radial μ) (Metric.ball P4.center R))
    (p : Plane true R (fun v => (μ v).2.1))
    (q : Plane false R (fun v => (μ v).2.2)) :
    ∃ s ≤ R, ∃ c d, Factors μ (1/2) s c d := by
  obtain ⟨r, hr, hrR, c, hc, hcp, hce⟩ := normalize hR p
  obtain ⟨t, ht, _, d, hd, hdp, hde⟩ := normalize hR q
  have h₁ := Metric.ball_subset_ball (x := P4.center) (min_le_left r t)
  have h₂ := Metric.ball_subset_ball (x := P4.center) (min_le_right r t)
  have hs := (min_le_left r t).trans hrR
  exact ⟨_, hs, c, d, lt_min hr ht, hlevel, hder, hsm.mono (Metric.ball_subset_ball hs),
    hc.mono h₁, hd.mono h₂, fun _ hv => hcp _ (h₁ hv), fun _ hv => hdp _ (h₂ hv),
    fun _ hv => hce _ (h₁ hv), fun _ hv => hde _ (h₂ hv)⟩

variable {G Y E A : Type*} [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace A]
  [ChartedSpace A Y] {I : ModelWithCorners ℝ E A}
  [Group G] [MulAction G Y]
  {split : G ≃* P6.Tor} {σ : D → Y} {ν : Y → P6.Values}

/-- No straightened chart, positive factors, local inverse or tube is supplied.
The base derivative is taken for the original translated disk. -/
theorem from_planes [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [I.Boundaryless] [IsManifold I ∞ Y]
    (hR : 0 < R)
    (hlevel : radial (ν ∘ σ) P4.center = 1/2)
    (hder : fderiv ℝ (radial (ν ∘ σ)) P4.center (1,0) = 1)
    (hsm : ContDiffOn ℝ ∞ (radial (ν ∘ σ)) (Metric.ball P4.center R))
    (p : Plane true R (fun v => (ν (σ v)).2.1))
    (q : Plane false R (fun v => (ν (σ v)).2.2))
    (heq : ∀ h v, v ∈ Metric.ball P4.center R → σ (rot h v) = split.symm (1,h) • σ v)
    (hstab : ∀ g : G, g • σ P4.center = σ P4.center → (split g).1 = 1)
    (hs : ∀ g : G, ContMDiff I I ∞ (fun y : Y => g • y))
    {U : Set (Circle × D)} (hU : IsOpen U) (hu : (1,P4.center) ∈ U)
    (hf : ContMDiffOn model I ∞ (P4.extend split σ) U)
    (L : TangentSpace model ((1:Circle),P4.center) ≃L[ℝ]
      TangentSpace I (P4.extend split σ (1,P4.center)))
    (hL : L.toContinuousLinearMap = mfderiv model I (P4.extend split σ) (1,P4.center))
    (hinv : ∀ (g : G) y, ν (g • y) = ν y) :
    ∃ s ≤ R, ∃ c d ρ e, Factors (ν ∘ σ) (1/2) s c d ∧
      IsStraight (ν ∘ σ) (1/2) s c d ρ e ∧ ∃ r : ℝ, r ≤ ρ ∧
      ∃ (f : PartialDiffeomorph model I (Circle × D) Y ∞)
        (k : P6.ConeChart (fun (g : G) (y : Y) => g • y) ν
          (Metric.ball (1/2 : ℝ) r) (r^2/2)),
        IsTube split (σ ∘ e) rot P4.center r f ∧ k.e.source = f.target ∧
        k.split = split ∧ ⇑k.e = P6.ConeChart.rearrange.symm ∘ f.symm ∧
        TauCeti.IsConvexChart ν f.target ∧
        ∀ y ∈ f.target, f.target ∩ ν ⁻¹' {ν y} = range (fun g : G => g • y) := by
  obtain ⟨s, hsr, c, d, H⟩ := both_factors hR hlevel hder hsm p q
  obtain ⟨ρ, e, h, hrest⟩ := H.cone
    (fun g v hv => heq g v (Metric.ball_subset_ball hsr hv))
    hstab hs (P4.transverse hf hU hu L hL) hinv
  exact ⟨s, hsr, c, d, ρ, e, H, h, hrest⟩

variable {X F B : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace B X] {J : ModelWithCorners ℝ F B}

/-- Agreement of the smooth level chart with the P6 orbit chart, on
the same domain with the same splitting. The radial condition uses
the actual norm coordinate and first moment on the cone. -/
theorem normalized_link {r : ℝ}
    {f : PartialDiffeomorph model I (Circle × D) Y ∞}
    (t : IsTube split σ rot P4.center r f)
    (k : P6.ConeChart (fun (g : G) (y : Y) => g • y) ν
      (Metric.ball (1/2 : ℝ) r) (r^2/2))
    (hk : k.e.source = f.target) (hsp : k.split = split)
    (hform : ⇑k.e = P6.ConeChart.rearrange.symm ∘ f.symm)
    (i : X → Y) (pr : Y → X) (hi : ContMDiff J I ∞ i) (hp : ContMDiff I J ∞ pr)
    (left : LeftInverse pr i) (radius : Y → ℝ) (pos : ∀ y, 0 < radius y)
    (unit : ∀ x, radius (i x) = 1) (right : ∀ y, radius y = 1 → i (pr y) = y)
    (reeb : ∀ y, (ν y).1 = (radius y)^2/2)
    (act : G → X → X) (compat : ∀ g x, i (act g x) = g • i x) :
    let m := fun x => (ν (i x)).2
    ∃ (d : PartialDiffeomorph linkModel J (Circle × Z) X ∞)
      (j : P6.Chart act m (r^2/2)),
      d.source = cyl Circle 0 r ∧ d.target = i ⁻¹' f.target ∧
      ⇑d = pr ∘ f ∘ insertLevel ∧ ⇑d.symm = dropLevel ∘ f.symm ∘ i ∧
      j.e.source = d.target ∧ j.split = split ∧ ⇑j.e = ⇑d.symm ∧
      TauCeti.IsConvexChart m d.target ∧ m '' d.target = P6.box (r^2/2) ∧
      ∀ x ∈ d.target, d.target ∩ m ⁻¹' {m x} = range (fun g => act g x) := by
  have hlevel (x : X) : (ν (i x)).1 = 1/2 := by rw [reeb, unit, one_pow]
  have hright (y : Y) (hy : (ν y).1 = 1/2) : i (pr y) = y := by
    rw [reeb] at hy
    exact right y (by nlinarith [pos y])
  have hreal (y : Y) (hy : y ∈ f.target) : (ν y).1 = (f.symm y).2.1 := by
    rw [k.normal y (hk.symm ▸ hy), hform]
    rfl
  obtain ⟨d, hd, hd', hfor, hback⟩ := P4.smooth_link t.pos f t.source i pr hi hp left
    (fun x hx => (hreal _ hx).symm.trans (hlevel x))
    (fun y hy h => hright y ((hreal _ hy).trans h))
  let j := k.link i pr hi.continuous hp.continuous left hlevel (fun y _ => hright y) act compat
  have hsrc : j.e.source = d.target := by
    rw [hd', ← hk]
    rfl
  refine ⟨d, j, hd, hd', hfor, hback, hsrc, hsp, ?_, hsrc ▸ j.isConvexChart,
    hsrc ▸ j.image_eq, ?_⟩
  · rw [hback]
    funext x
    change (k.e (i x)).2 = _
    rw [hform]
    rfl
  · rw [← hsrc]
    exact fun _ hx => j.fiber hx

end P5
#check P5.both_factors
#print axioms P5.both_factors
#check P5.from_planes
#print axioms P5.from_planes
#check P5.normalized_link
#print axioms P5.normalized_link
