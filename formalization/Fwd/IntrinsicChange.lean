import Fwd.IntrinsicContact
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Fwd.Warp
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 32768
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} {g : Metric V} {C : Conn (T V)} {x : V}

variable {J : ComplexField V}
def form (g : Metric V) (J : ComplexField V) (x : V) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)
    (eta g J x)
theorem formSmooth (h : Cone s g C) (hJ : Parallel s g C J) (hx : x ∈ s) :
    ContDiffAt ℝ ∞ (form g J) x := by
  have d : ContDiffAt ℝ ∞ (eta g J) x := (h.smooth _ hx).clm_apply (smoothXi hJ hx)
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.contDiff.contDiffAt.comp x d

theorem formD (h : Cone s g C) (hJ : Parallel s g C J) (hx : x ∈ s) (u v : V) :
    extDeriv (form g J) x ![u,v] = alt (eta g J) x u v := by
  rw [extDeriv_apply ((formSmooth h hJ hx).differentiableAt (by simp)),Fin.sum_univ_two]
  change (-1:ℤ)^0 • fderiv ℝ (fun t => eta g J t v) x u +
    (-1:ℤ)^1 • fderiv ℝ (fun t => eta g J t u) x v = _
  simp [alt,sub_eq_add_neg]

def liftMap (T₀ : V →L[ℝ] V) (u : T V) : T V := (u.1,T₀ u.2)
def extend (F : V → V) (p : T V) : T V := (p.1,F p.2)
theorem extend_deriv {F : V → V} (hf : DifferentiableAt ℝ F x) (u : T V) :
    fderiv ℝ (extend F) (leaf x) u = liftMap (fderiv ℝ F x) u := by
  have t := (hasFDerivAt_fst (𝕜:=ℝ) (p:=leaf x)).prodMk
    (hf.hasFDerivAt.comp (leaf x) (hasFDerivAt_snd (𝕜:=ℝ) (p:=leaf x)))
  exact congrArg (fun b : T V →L[ℝ] T V => b u) t.fderiv

variable {g' : Metric V} {C' : Conn (T V)} {J' : ComplexField V} {F : V → V}

def Preserves (g g' : Metric V) (J J' : ComplexField V) (F : V → V) (x : V) : Prop :=
  let D := fderiv ℝ (extend F) (leaf x)
  (∀ u v, G g (leaf x) u v = G g' (leaf (F x)) (D u) (D v)) ∧
  ∀ u, D (J (leaf x) u) = J' (leaf (F x)) (D u)

theorem restrictMap (hf : DifferentiableAt ℝ F x)
    (pres : Preserves g g' J J' F x) :
    (∀ u w, g x u w = g' (F x) (fderiv ℝ F x u) (fderiv ℝ F x w)) ∧
    fderiv ℝ F x (xi J x) = xi J' (F x) ∧
    ∀ u, form g J x ![u] = form g' J' (F x) ![fderiv ℝ F x u] := by
  have m (u w : V) : g x u w = g' (F x) (fderiv ℝ F x u) (fderiv ℝ F x w) := by
    have e := pres.1 (hor u) (hor w)
    rw [extend_deriv hf,extend_deriv hf] at e
    simpa [G,liftMap,hor,leaf] using e
  have a : fderiv ℝ F x (xi J x) = xi J' (F x) := by
    have e := pres.2 rad
    rw [extend_deriv hf,extend_deriv hf,show liftMap (fderiv ℝ F x) rad = rad by
      simp [rad,liftMap]] at e
    exact congrArg Prod.snd e
  refine ⟨m,a,fun u => ?_⟩
  change g x (xi J x) u = g' (F x) (xi J' (F x)) (fderiv ℝ F x u)
  rw [m,a]

/-- Affine connection law on the positive cone in adapted charts. -/
def Changes (C C' : Conn (T V)) (F : V → V) (x : V) : Prop :=
  let D := fderiv ℝ (extend F) (leaf x)
  ∀ u v, D (C (leaf x) u v) =
    hor (fderiv ℝ (fun t => fderiv ℝ F t v.2) x u.2) +
      C' (leaf (F x)) (D u) (D v)

theorem restrictLC (hf : DifferentiableAt ℝ F x) (hc : Changes C C' F x) (u v : V) :
    fderiv ℝ F x (gamma C x u v) =
      fderiv ℝ (fun t => fderiv ℝ F t v) x u +
        gamma C' (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) := by
  have e := hc (hor u) (hor v)
  rw [extend_deriv hf,extend_deriv hf,extend_deriv hf] at e
  exact congrArg Prod.snd e

#check formD
#print axioms formD
#check restrictMap
#print axioms restrictMap
#check restrictLC
#print axioms restrictLC
end Fwd.Warp
