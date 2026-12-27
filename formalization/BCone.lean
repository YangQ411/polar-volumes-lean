import BMoment

open Filter Topology
namespace P2B
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def liouville (ω : V → V →L[ℝ] V →L[ℝ] ℝ) (R : V → V) (x : V) : V →L[ℝ] ℝ :=
  (1/2 : ℝ) • ω x (R x)

/-- Cone moment identity in a local chart. Γ gives the connection coefficients.
The parallel, radial and torsion-free equations are pointwise, while preservation
is the invariance of the radial contraction under the transported flow. -/
theorem coneMoment (x : V) (ω : V → V →L[ℝ] V →L[ℝ] ℝ) (R X : V → V)
    (Γ : V → V → V) (torsion : ∀ v w, Γ v w = Γ w v)
    (skew : ∀ v w, ω x v w = -ω x w v)
    (dω : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) (dR dX : V →L[ℝ] V)
    (hω : HasFDerivAt ω dω x) (hR : HasFDerivAt R dR x) (hX : HasFDerivAt X dX x)
    (parallel : ∀ v u w, dω v u w = ω x (Γ v u) w + ω x u (Γ v w))
    (radial : ∀ v, dR v + Γ v (R x) = v)
    (γ : ℝ → V) (U : ℝ → V → V)
    (g0 : γ 0 = x) (u0 : ∀ v, U 0 v = v)
    (g' : HasDerivAt γ (X x) 0) (u' : ∀ v, HasDerivAt (fun t => U t v) (dX v) 0)
    (inv : ∀ v, ∀ᶠ t in 𝓝 0, ω (γ t) (R (γ t)) (U t v) = ω x (R x) v) :
    HasFDerivAt (fun y => (1/2 : ℝ) * ω y (R y) (X y)) (-ω x (X x)) x := by
  let A : V →L[ℝ] V →L[ℝ] ℝ := (1/2:ℝ) • ((ω x).comp dR + dω.flip (R x))
  have hA : HasFDerivAt (liouville ω R) A x :=
    (hω.clm_apply hR).const_smul (1/2:ℝ)
  have form (v w : V) : A v w = (1/2:ℝ) * (ω x v w + ω x (R x) (Γ v w)) := by
    change (1/2:ℝ) * (ω x (dR v) w + dω v (R x) w) = _
    rw [parallel, ← add_assoc, ← add_apply, ← map_add, radial]
  have sign : A.flip (X x) - A (X x) = -ω x (X x) := by
    ext v
    change A v (X x) - A (X x) v = -ω x (X x) v
    rw [form, form, torsion v, skew v (X x)]
    ring
  rw [← sign]
  exact hamiltonian x _ X A dX hA hX γ U g0 u0 g' u' (fun v =>
    (inv v).mono fun t ht => congrArg (fun a : ℝ => (1/2:ℝ) * a) ht)

/-- Invariance of a Hamiltonian along another orbit implies pointwise isotropy. -/
theorem orbitIsotropic (x X Z : V) (ω : V →L[ℝ] V →L[ℝ] ℝ)
    (f : V → ℝ) (df : HasFDerivAt f (-ω X) x)
    (γ : ℝ → V) (g0 : γ 0 = x) (g' : HasDerivAt γ Z 0)
    (inv : ∀ᶠ t in 𝓝 0, f (γ t) = f x) : ω X Z = 0 := by
  have df' : HasFDerivAt f (-ω X) (γ 0) := g0.symm ▸ df
  have eq := (df'.comp_hasDerivAt 0 g').unique
    ((hasDerivAt_const (0:ℝ) (f x)).congr_of_eventuallyEq inv)
  simpa using eq

end
#check coneMoment
#print axioms coneMoment
#check orbitIsotropic
#print axioms orbitIsotropic
end P2B
