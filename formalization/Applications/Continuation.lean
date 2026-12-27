import Results
noncomputable section
namespace PolarVolumes.LocalLift.FConsumer
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I] [Nonempty ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {φ : Plane → ℝ} {q : Plane → Plane}
    (ht : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ q) {A : Cover I Z4 Plane}
    (H : Genuine v z A) (hr : EntropyReference ht hv T.target φ q)
    (hg : GoodCone.good v F.next) (htr : TraceRef.GlobalTrace v F z)

include hz H hr in
/-- 1. Nonempty set and an actual nontrivial interval from zero using just openness. -/
theorem positive_start :
    (pathISet ht hv T).Nonempty ∧ ∃ d : ℝ, 0 < d ∧ Icc 0 d ⊆ pathISet ht hv T := by
  have hzero : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have p := path_I_start ht hv hz T H (α:=1/2) (by norm_num) (by norm_num) hr
  have h := path_I_relatively_open ht hv hz T H (α:=1/2) (by norm_num) (by norm_num) hr hzero p
  obtain ⟨r,hpos,hu⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨⟨0,hzero,p⟩,min 1 (r/2),by positivity,?_⟩
  intro s hs
  have h1 := le_min_iff.mp hs.2
  have h2 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,h1.1⟩
  refine ⟨h2,hu ⟨?_,h2⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
  linarith only [hpos,h1.2]

include hz H hr in
/-- 2. The entire relative ball is filled, including its possible parameter endpoints. -/
theorem relative_ball {t : ℝ} (h : t ∈ pathISet ht hv T) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Icc (0:ℝ) 1, |s-t| < r →
      ∃ f p c, Primal (body v z) f p ∧ Normalized f φ q ∧
        First φ p q s c ∧ Reconstructed ht hv T.target f p ∧
        range p = interior (body v z) := by
  have ho := path_I_relatively_open ht hv hz T H (α:=1/3) (by norm_num) (by norm_num) hr h.1 h.2
  obtain ⟨r,hr',hs⟩ := Metric.mem_nhdsWithin_iff.mp ho
  refine ⟨r,hr',?_⟩
  intro s hi hd
  have hb : s ∈ Metric.ball t r := by rwa [Metric.mem_ball,Real.dist_eq]
  obtain ⟨f,p,c,hp,hn,he,hR⟩ := hs ⟨hb,hi⟩
  exact ⟨f,p,c,hp,hn,he,hR,hp.image T.target⟩

include hz H hr in
/-- 3. A nearby solution, once reconstructed, yields fresh E flow data at
each exponent, with the same potential, gradient and scalar. -/
theorem restart_all_exponents {t : ℝ} (h : t ∈ pathISet ht hv T) :
    ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] t, ∃ f p c k,
      Primal (body v z) f p ∧ Normalized f φ q ∧ First φ p q s c ∧
      Reconstructed ht hv T.target f p ∧
      ∀ α : ℝ, 0 < α → α < 1 → OpenAt ht hv T A α k f p .first s c := by
  have ho := path_I_relatively_open ht hv hz T H (α:=1/2) (by norm_num) (by norm_num) hr h.1 h.2
  filter_upwards [self_mem_nhdsWithin,ho] with s hs sol
  obtain ⟨f,p,c,hp,hn,he,hR⟩ := sol
  obtain ⟨u,k,du,dk,hd,ef,ep⟩ := hR
  refine ⟨f,p,c,k,hp,hn,he,⟨u,k,du,dk,hd,ef,ep⟩,?_⟩
  intro α ha hb
  have hflow := smooth_admissible_open ht hv hz T u k du dk hd H ha hb hr .first 0 s c hs
  dsimp only at hflow
  rw [ep,ef] at hflow
  simp only [sub_zero] at hflow
  exact hflow hn he

include hz hr hg htr in
/-- 4. Constants precede the entire index type, family and points. Control differences
between any two family members and compare each Hessian to the reference. -/
theorem uniform_family :
    ∃ M D B R : ℝ, 0 < B ∧ 0 < R ∧
    ∀ (J : Type) (t c : J → ℝ) (f : J → Plane → ℝ) (p : J → Plane → Plane),
      (∀ i, t i ∈ Icc (0:ℝ) 1 ∧ Primal (body v z) (f i) (p i) ∧
        Normalized (f i) φ q ∧ First φ (p i) q (t i) (c i) ∧
        Reconstructed ht hv T.target (f i) (p i)) →
      ∀ i j x d, |f i x - f j x| ≤ 2*M ∧ |c i - c j| ≤ 2*D ∧
        Real.exp (-(2*D)) ≤ jacobian (p i) x / jacobian q x ∧
        jacobian (p i) x / jacobian q x ≤ Real.exp (2*D) ∧
        1/B * Gap.Q φ x d ≤ Gap.Q (f i) x d ∧ Gap.Q (f i) x d ≤ R*B * Gap.Q φ x d := by
  obtain ⟨M,D,B,R,hB,hR,_,hu⟩ := fixed_metric ht hv hz T hr hg htr
  refine ⟨M,D,B,R,hB,hR,?_⟩
  intro J t c f p h i j x d
  have a (k : J) := hu _ _ _ _ (h k).1 (h k).2.1 (h k).2.2.1 (h k).2.2.2.1 (h k).2.2.2.2
  refine ⟨?_,?_,((a i).1.2 x).2.1,((a i).1.2 x).2.2,((a i).2.2 x).2.1 d⟩
  · rw [← sub_sub_sub_cancel_right (f i x) (f j x) (φ x),two_mul]
    exact (abs_sub _ _).trans (add_le_add ((a i).1.2 x).1 ((a j).1.2 x).1)
  · rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (a i).1.1 (a j).1.1)

include hz H hr hg htr in
/-- 5. Finitely many failures in the sequence are harmless. Each target
point has a unique preimage for a limit solution. -/
theorem eventual_limit {t : ℕ → ℝ} {s : ℝ} (hl : Tendsto t atTop (𝓝 s))
    (hs : ∀ᶠ n in atTop, t n ∈ pathISet ht hv T) :
    s ∈ Icc (0:ℝ) 1 ∧ ∃ f p c, Primal (body v z) f p ∧ Normalized f φ q ∧
      First φ p q s c ∧ Reconstructed ht hv T.target f p ∧
      ∀ y ∈ interior (body v z), ∃! x, p x = y := by
  have hm := fixed_metric ht hv hz T hr hg htr
  obtain ⟨hi,f,p,c,hp,hn,he,hR⟩ :=
    (path_I_relatively_closed ht hv T H hr hm).mem_of_tendsto hl hs
  refine ⟨hi,f,p,c,hp,hn,he,hR,?_⟩
  intro y hy
  obtain ⟨x,hx⟩ := (show y ∈ range p by rwa [hp.image T.target])
  exact ⟨x,hx,fun _ hw => hp.injective (hw.trans hx.symm)⟩

include hz H hr hg htr in
/-- 6. For an actual family approaching the endpoint we recover the gradient,
the limiting density, and the scalar limit on one subsequence. -/
theorem extract_at_endpoint {t c : ℕ → ℝ} {f : ℕ → Plane → ℝ} {p : ℕ → Plane → Plane}
    (hl : Tendsto t atTop (𝓝 1)) (hi : ∀ n, t n ∈ Icc (0:ℝ) 1)
    (h : ∀ n, Primal (body v z) (f n) (p n) ∧ Normalized (f n) φ q ∧
        First φ (p n) q (t n) (c n) ∧ Reconstructed ht hv T.target (f n) (p n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u g,
      Primal (body v z) u g ∧ Normalized u φ q ∧ First φ g q 1 0 ∧
      Equation u φ g q 0 0 ∧ Reconstructed ht hv T.target u g ∧
      Tendsto (c ∘ σ) atTop (𝓝 0) ∧
      ∀ x, Tendsto (fun n => f (σ n) x) atTop (𝓝 (u x)) ∧
        Tendsto (fun n => p (σ n) x) atTop (𝓝 (g x)) ∧
        Tendsto (fun n => jacobian (p (σ n)) x) atTop (𝓝 (9 * Real.exp (-3 * φ x))) := by
  have hm := fixed_metric ht hv hz T hr hg htr
  obtain ⟨σ,hσ,d,u,_,hd,hu,hn,he,hR,hj⟩ :=
    path_I_primal_convergence ht hv T H hr hm path_I_uniform_lip hl hi h
  obtain ⟨hzero,hII⟩ := T.join d _ _ hu he
  subst d
  refine ⟨σ,hσ,u,_,hu,hn,he,hII,hR,hd,?_⟩
  intro x
  refine ⟨(hj x).1,(hj x).2.1,?_⟩
  have hdet := deshift hu T.reference hII x
  simp only [Sublevel.path,zero_mul,sub_zero,one_mul,zero_add,zero_sub] at hdet
  simpa only [hdet,neg_mul] using (hj x).2.2.1

include hz H hr hg htr in
/-- 7. Eliminate the scalar from the global existence theorem by mass. -/
theorem all_parameters (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ f p, Primal (body v z) f p ∧ Normalized f φ q ∧
      First φ p q s (Real.log (volume.real (body v z) /
        (∫ x, Real.exp (s * ricci φ q x) * jacobian q x))) ∧
      Reconstructed ht hv T.target f p ∧ range p = interior (body v z) := by
  have hm := fixed_metric ht hv hz T hr hg htr
  obtain ⟨f,p,c,hp,hn,he,hR⟩ := (path_I_global_existence ht hv hz T H hr hm).2 s hs
  rw [first_scalar T.target hp T.reference he] at he
  exact ⟨f,p,hp,hn,he,hR,hp.image T.target⟩

include hz H hr hg htr in
/-- 8. At the midpoint the spatial difference of twice the log ratio
is exactly the reference Ricci difference. -/
theorem midpoint :
    ∃ f p, Primal (body v z) f p ∧ Normalized f φ q ∧ Reconstructed ht hv T.target f p ∧
      ∀ x y, 2 * (Real.log (jacobian p x / jacobian q x) -
        Real.log (jacobian p y / jacobian q y)) = ricci φ q x - ricci φ q y := by
  obtain ⟨f,p,hp,hn,he,hR,_⟩ :=
    all_parameters ht hv hz T H hr hg htr (1/2) (by constructor <;> norm_num)
  refine ⟨f,p,hp,hn,hR,?_⟩
  intro x y
  rw [he x,he y]
  ring

include hz H hr hg htr in
/-- 9. At parameter one the Jacobian is exactly the reference density
with factor nine and no additive gauge left. -/
theorem endpoint_density :
    ∃ f p, Primal (body v z) f p ∧ Normalized f φ q ∧ First φ p q 1 0 ∧
      Reconstructed ht hv T.target f p ∧ ∀ x, jacobian p x = 9 * Real.exp (-3 * φ x) := by
  have hm := fixed_metric ht hv hz T hr hg htr
  obtain ⟨f,p,hp,hn,he,hj,hR⟩ := path_I_endpoint ht hv hz T H hr hm
  refine ⟨f,p,hp,hn,he,hR,?_⟩
  intro x
  simpa [Sublevel.path,neg_mul] using deshift hp T.reference hj x

include hz H hr hg htr in
/-- 10. The set of attainable endpoint corrections is the singleton {0}.
Neither nonemptiness nor the endpoint equation is assumed. -/
theorem scalar_set :
    {c : ℝ | ∃ f p, Primal (body v z) f p ∧ Normalized f φ q ∧ First φ p q 1 c ∧
      Reconstructed ht hv T.target f p} = {0} := by
  ext c
  constructor
  · rintro ⟨f,p,hp,_,he,_⟩
    exact (first_end T.target hp T.reference T.mass he).1
  · intro hc
    obtain ⟨f,p,hp,hn,he,hR,_⟩ := endpoint_density ht hv hz T H hr hg htr
    exact ⟨f,p,hp,hn,(show c = 0 from hc).symm ▸ he,hR⟩

include hz H hr hg htr in
/-- 11. An endpoint simultaneously solves both equations. Holding its
gradient fixed, no other scalar solves the zero-time second equation. -/
theorem unique_join_correction :
    ∃ f p, Primal (body v z) f p ∧ Normalized f φ q ∧ First φ p q 1 0 ∧
      Equation f φ p q 0 0 ∧ Reconstructed ht hv T.target f p ∧
      ∀ c : ℝ, Equation f φ p q 0 c ↔ c = 0 := by
  have hm := fixed_metric ht hv hz T hr hg htr
  obtain ⟨f,p,hp,hn,he,hj,hR,_⟩ := path_II_actual_start ht hv hz T H hr hm
  refine ⟨f,p,hp,hn,he,hj,hR,?_⟩
  intro c
  constructor
  · intro hc
    exact add_left_cancel ((hc 0).symm.trans (hj 0))
  · rintro rfl
    exact hj

include hz H hr hg htr in
/-- 12. Consume the actual endpoint as an unshifted labelled barrier.
Check the normalization in the reference measure and the origin discriminant. -/
theorem labelled_normalization :
    ∃ (u : Plane → ℝ) (k : Plane → Plane)
      (du : ∀ y ∈ body v z, HasFDerivAt u (cot (k y)) y)
      (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
      (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y),
      let W := Weight.asBarrier v F z u k hv du dk hd ht T.target.compact
      0 < Weight.disc v F z (fderiv ℝ k) 0 ∧
      (∫ x, (W.ψ x - φ x) * jacobian q x) = 0 ∧
      First φ W.q q 1 0 ∧ Equation W.ψ φ W.q q 0 0 ∧ range W.q = interior (body v z) := by
  obtain ⟨f,p,hp,hn,he,hj,⟨u,k,du,dk,hd,ef,ep⟩,_⟩ :=
    unique_join_correction ht hv hz T H hr hg htr
  subst f p
  exact ⟨u,k,du,dk,hd,hd 0 (interior_subset T.target.inside),hn,he,hj,hp.image T.target⟩

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- 13. No free geometric or PDE input. Obtain an actual pentagon endpoint,
the gradient image and the Jacobian density at its minimizing center. -/
theorem pentagon_density :
    ∃ z, Comparison.Statement PentagonGeometry.fan z 3 11 univ ∧
      ReebSlice.Minimizes PentagonToric.ray (Comparison.direction z) ∧
      ∃ (f₀ : Plane → ℝ) (p₀ : Plane → Plane)
        (D : PathData (body PentagonToric.ray z) f₀ p₀),
        EntropyReference PentagonToric.height_one GoodCone.Pentagon.dual_eq D.target f₀ p₀ ∧
        ∃ f p, Primal (body PentagonToric.ray z) f p ∧ Normalized f f₀ p₀ ∧
          First f₀ p p₀ 1 0 ∧ Equation f f₀ p p₀ 0 0 ∧
          Reconstructed PentagonToric.height_one GoodCone.Pentagon.dual_eq D.target f p ∧
          range p = interior (body PentagonToric.ray z) ∧
          ∀ x, jacobian p x = 9 * Real.exp (-3 * f₀ x) := by
  obtain ⟨z,hz,hm,_,_,_,_,f₀,p₀,D,hr,_,_,_,_,_,f,p,hp,hn,he,hj,hR,_⟩ :=
    pentagon_path_I_endpoint
  refine ⟨z,hz,hm,f₀,p₀,D,hr,f,p,hp,hn,he,hj,hR,hp.image D.target,?_⟩
  intro x
  simpa [Sublevel.path,neg_mul] using deshift hp D.reference hj x

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- 14. No free geometric or PDE input. Obtain both the half-time stage
and the junction for the same algebraic hexagon center and entropy pair. -/
theorem hexagon_two_times :
    ∃ a ∈ Ioo (0:ℝ) 1, HexagonExact.poly a = 0 ∧
      Comparison.Statement HexagonFan.fan ![1,3*a] 2 3 Flow.diagonal ∧
      ReebSlice.Minimizes HexagonToric.ray ![3,9*a,3] ∧
      ∃ (f₀ : Plane → ℝ) (p₀ : Plane → Plane)
        (D : PathData (body HexagonToric.ray ![1,3*a]) f₀ p₀),
        EntropyReference HexagonToric.height_one GoodCone.Hexagon.dual_eq D.target f₀ p₀ ∧
        PathISolved HexagonToric.height_one GoodCone.Hexagon.dual_eq D (1/2) ∧
        ∃ f p, Primal (body HexagonToric.ray ![1,3*a]) f p ∧ Normalized f f₀ p₀ ∧
          First f₀ p p₀ 1 0 ∧ Equation f f₀ p p₀ 0 0 ∧
          Reconstructed HexagonToric.height_one GoodCone.Hexagon.dual_eq D.target f p ∧
          ∀ x, jacobian p x = 9 * Real.exp (-3 * f₀ x) := by
  obtain ⟨a,ha,hpoly,hz,hm,_,_,_,_,f₀,p₀,D,hr,_,_,_,_,stages,f,p,hp,hn,he,hj,hR,_⟩ :=
    hexagon_path_I_endpoint
  refine ⟨a,ha,hpoly,hz,hm,f₀,p₀,D,hr,stages (1/2) (by constructor <;> norm_num),
    f,p,hp,hn,he,hj,hR,?_⟩
  intro x
  simpa [Sublevel.path,neg_mul] using deshift hp D.reference hj x

include hz H hr hg htr in
/-- 15. Extract a nonzero initial parameter interval for II on the very
same cover and entropy data, using the actual E branch at the junction. -/
theorem local_second :
    ∃ f p, Primal (body v z) f p ∧ Normalized f φ q ∧
      First φ p q 1 0 ∧ Equation f φ p q 0 0 ∧ Reconstructed ht hv T.target f p ∧
      ∃ k, OpenAt ht hv T A (1/2) k f p .second 0 0 ∧
      ∃ d ∈ Ioo (0:ℝ) 1, ∀ s ∈ Icc 0 d, ∃ u g c,
        Primal (body v z) u g ∧ Normalized u φ q ∧ Equation u φ g q s c ∧
        Reconstructed ht hv T.target u g := by
  have hm := fixed_metric ht hv hz T hr hg htr
  obtain ⟨f,p,hp,hn,he,hj,hR,k,flow⟩ := path_II_actual_start ht hv hz T H hr hm
  have hflow := flow (1/2) (by norm_num) (by norm_num)
  refine ⟨f,p,hp,hn,he,hj,hR,k,hflow,?_⟩
  obtain ⟨L,Q,n,a,g,B,C,_,_,_,_,u,_,hnear⟩ := hflow
  obtain ⟨r,hpos,hu⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  have hb : min ((1:ℝ)/2) (r/2) < 1 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨min (1/2) (r/2),⟨by positivity,hb⟩,?_⟩
  intro s hs
  have hs' : s ∈ permitted .second 0 := by
    change (0:ℝ) + s ∈ Ico 0 1
    rw [zero_add]
    exact ⟨hs.1,hs.2.trans_lt hb⟩
  have hs'' : s ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    linarith only [hpos,(le_min_iff.mp hs.2).2]
  obtain ⟨_,_,_,_,_,_,_,hP,hN,hE,hD⟩ := hu ⟨hs'',hs'⟩
  rw [zero_add,zero_add] at hE
  exact ⟨_,_,(u s).2,hP,hN,hE,hD⟩

#print axioms positive_start
#print axioms relative_ball
#print axioms restart_all_exponents
#print axioms uniform_family
#print axioms eventual_limit
#print axioms extract_at_endpoint
#print axioms all_parameters
#print axioms midpoint
#print axioms endpoint_density
#print axioms scalar_set
#print axioms unique_join_correction
#print axioms labelled_normalization
#print axioms pentagon_density
#print axioms hexagon_two_times
#print axioms local_second
end PolarVolumes.LocalLift.FConsumer
