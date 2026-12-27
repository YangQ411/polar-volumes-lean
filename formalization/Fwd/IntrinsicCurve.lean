import Fwd.IntrinsicLC
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Fwd.Warp
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 32768
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} {g : Metric V} {C : Conn (T V)} {x : V}

def curve (Γ : V → V → V → V) (x u y w : V) : V :=
  fderiv ℝ (fun z => Γ z y w) x u - fderiv ℝ (fun z => Γ z u w) x y +
  Γ x u (Γ x y w) - Γ x y (Γ x u w)
def coneCurve (C : Conn (T V)) : T V → T V → T V → T V → T V :=
  curve (fun p u v => C p u v)

theorem diffC (h : Cone s g C) (hx : x ∈ s) (u v : T V) :
    DifferentiableAt ℝ (fun z => C z u v) (leaf x) := by
  have D := (h.regular _ (within hx)).differentiableAt (by simp)
  exact (D.clm_apply (differentiableAt_const (c := u))).clm_apply
    (differentiableAt_const (c := v))

theorem diffLeaf {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : T V → X}
    (h : DifferentiableAt ℝ f (leaf x)) (u : V) :
    fderiv ℝ (f ∘ leaf) x u = fderiv ℝ f (leaf x) (hor u) := by
  have D := ((hasFDerivAt_const (𝕜 := ℝ) (c := (1:ℝ)) (x := x)).prodMk
    (hasFDerivAt_id (𝕜:=ℝ) x))
  have e := h.hasFDerivAt.comp x D
  exact congrArg (fun b : V →L[ℝ] X => b u) e.fderiv

theorem diffGam (h : Cone s g C) (hx : x ∈ s) (u y w : V) :
    fderiv ℝ (fun z => gamma C z y w) x u =
    (fderiv ℝ (fun z => C z (hor y) (hor w)) (leaf x) (hor u)).2 := by
  have h₁ := diffC h hx (hor y) (hor w)
  refine (diffLeaf h₁.snd u).trans ?_
  exact congrArg (fun b : T V →L[ℝ] V => b (hor u)) h₁.hasFDerivAt.snd.fderiv

theorem dNormal (h : Cone s g C) (hx : x ∈ s) (y w : V) :
    (fderiv ℝ (fun z => C z (hor y) (hor w)) (leaf x) rad).1 = -g x y w := by
  have D := diffC h hx (hor y) (hor w)
  have E := (hasDerivAt_id' (1:ℝ)).prodMk (hasDerivAt_const (1:ℝ) x)
  have H := D.hasFDerivAt.fst.comp_hasDerivAt_of_eq (1:ℝ) E rfl
  have e : (fun r : ℝ => (C (r,x) (hor y) (hor w)).1) =ᶠ[𝓝 1]
      (fun r : ℝ => -r * g x y w) := by
    filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 1 from one_pos)] with r hr
    exact horizontal h (p := (r,x)) ⟨hr,hx⟩ _ _
  have J := ((hasDerivAt_id' (1:ℝ)).neg.mul_const (g x y w)).congr_of_eventuallyEq e
  simpa [rad] using H.unique J

theorem dMixed (h : Cone s g C) (hx : x ∈ s) (y w : V) :
    fderiv ℝ (fun z => C z rad (hor w)) (leaf x) (hor y) = 0 := by
  rw [← diffLeaf (diffC h hx _ _)]
  have e : ((fun z => C z rad (hor w)) ∘ leaf) =ᶠ[𝓝 x] (fun _ => hor w) := by
    filter_upwards [h.opened.mem_nhds hx] with u hu
    rw [Function.comp_apply,mixed h (within hu)]
    simp [leaf,hor]
  rw [e.fderiv_eq]
  simp

theorem radialCurve (h : Cone s g C) (hx : x ∈ s) (y w : V) :
    (coneCurve C (leaf x) rad (hor y) (hor w)).1 = 0 := by
  have e : C (leaf x) rad (hor w) = hor w := by
    rw [mixed h (within hx)]
    simp [leaf,hor]
  unfold coneCurve curve
  dsimp only
  rw [dMixed h hx, e]
  simp only [Prod.fst_sub,Prod.fst_add,dNormal h hx,radial h (within hx),
    horizontal h (within hx)]
  simp [leaf]

theorem splitC (h : Cone s g C) (hx : x ∈ s) (u : V) (v : T V) :
    (C (leaf x) (hor u) v).2 = v.1 • u + gamma C x u v.2 := by
  have e : C (leaf x) (hor u) rad = hor u := by
    rw [h.torsion _ (within hx),mixed h (within hx)]
    simp [leaf,hor]
  conv_lhs =>
    rw [show v = v.1 • (rad : T V) + hor v.2 by simp [rad,hor]]
    rw [map_add,map_smul,e]
  rfl

theorem gauss (h : Cone s g C) (hx : x ∈ s) (u y w : V) :
    (coneCurve C (leaf x) (hor u) (hor y) (hor w)).2 =
      curve (gamma C) x u y w - g x y w • u + g x u w • y := by
  unfold coneCurve curve
  simp only [Prod.snd_sub,Prod.snd_add,← diffGam h hx]
  rw [splitC h hx u (C (leaf x) (hor y) (hor w)),splitC h hx y (C (leaf x) (hor u) (hor w)),horizontal h (within hx),horizontal h (within hx)]
  change _ + ((-(1:ℝ) * g x y w) • u + gamma C x u (gamma C x y w)) -
      ((-(1:ℝ) * g x u w) • y + gamma C x y (gamma C x u w)) = _
  simp only [neg_mul,one_mul,neg_smul]
  abel

#check radialCurve
#print axioms radialCurve
#check gauss
#print axioms gauss
end Fwd.Warp
