import Results.HLogGram
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)



def fullLog (s a : Space) : W := fun i => (s i : ℂ) + 2 * a i * Complex.I

def fullMap (p : Space × Space) := P.write (P.expo (fullLog p.1 p.2))

theorem cone_inj : InjOn (fullMap P) (univ ×ˢ angles) := by
  rintro ⟨s,a⟩ ⟨_,ha⟩ ⟨t,b⟩ ⟨_,hb⟩ eq
  have h : uniformize (fullLog s a) = uniformize (fullLog t b) := by
    apply separate (uniformize_torus _) (uniformize_torus _) P.hv
    intro m
    change P.write (P.expo (fullLog s a)) = P.write (P.expo (fullLog t b)) at eq
    rw [← P.expo_character _ m,← P.expo_character _ m,eq]
  have e (i) : s i = t i ∧ a i = b i := by
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrFun h i)
    have h1 := congrArg Complex.re hn
    have h2 := congrArg Complex.im hn
    simp [fullLog,Complex.div_ofNat_re,Complex.div_ofNat_im] at h1 h2
    exact ⟨by linarith,unique_angle (ha i trivial) (hb i trivial) n (by linarith)⟩
  exact Prod.ext (funext fun i => (e i).1) (funext fun i => (e i).2)

theorem cone_coordinates :
    BijOn (fullMap P) (univ ×ˢ angles)
      (Transfer.regularOrbit v) := by
  refine ⟨?_,cone_inj P,?_⟩
  · rintro ⟨s,a⟩ _
    intro m
    unfold fullMap
    rw [P.expo_character]
    exact χ_ne (uniformize_torus _) _
  rintro x hr
  have ht : P.read x ∈ torus := by
    intro i
    have r (b) : P.ratio b x.val ≠ 0 := div_ne_zero (hr _) (pow_ne_zero _ (hr _))
    fin_cases i
    · exact r _
    · exact r _
    · exact hr P.w
  obtain ⟨w,hw⟩ := P.expo_onto ht
  have hew : P.write (P.expo w) = x := by rw [hw,P.write_read x (hr P.w)]
  let s := logReal w
  choose a ha n hn using fun i => representative ((w i).im/2)
  have eq : uniformize w = uniformize (fullLog s a) := by
    funext i
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨n i,?_⟩
    apply Complex.ext <;> simp [fullLog,s,logReal,Complex.div_ofNat_re,Complex.div_ofNat_im]
    linarith [hn i]
  refine ⟨(s,a),⟨trivial,fun i _ => ha i⟩,?_⟩
  change P.write (P.expo (fullLog s a)) = x
  rw [← hew]
  apply Subtype.ext
  funext m
  rw [P.expo_character,P.expo_character,eq]


end PolarVolumes.Analytic.LinkIntegral
