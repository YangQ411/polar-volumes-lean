import Fwd.SphereGram
import Fwd.RoundFlat
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
open MeasureTheory Set Metric TopologicalSpace
open PolarVolumes PolarVolumes.Analytic LinkIntegral ConeHessian Area Comparison
open scoped Real ContDiff Manifold Matrix InnerProductSpace ENNReal IntermediateField
noncomputable section
namespace Fwd.Round
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000
local instance fiveReal : Fact (Module.finrank ℝ E = 5+1) := ⟨rank⟩

abbrev ν := (volume : Measure E).toSphere
def density (u : R5 → ↥S) (x : R5) : ℝ≥0∞ :=
  let L := mfderiv 𝓘(ℝ,R5) (𝓡 5) u x
  ENNReal.ofReal (Real.sqrt (Matrix.of fun i j => g (u x) (L (frame5 i)) (L (frame5 j))).det)

theorem gram (u : R5 → ↥S) (V : Set R5) (hV : MeasurableSet V)
    (hg : ∀ x ∈ V, MDifferentiableAt 𝓘(ℝ,R5) (𝓡 5) u x) (hi : InjOn u V)
    (B : Set ↥S) (hB : MeasurableSet B) (h : u '' V = B) :
    ν B = ∫⁻ x in V, density u x := by
  have d (x : R5) (hx : x ∈ V) : DifferentiableAt ℝ (Subtype.val ∘ u) x :=
    (((smooth.2.2.2.2.2.2 (u x)).mdifferentiableAt (by simp)).comp x (hg x hx)).differentiableAt
  rw [ν,sphereGram u V hV d hi B hB h]
  apply setLIntegral_congr_fun hV
  intro x hx
  have eq : gram5 (Subtype.val ∘ u) x = Matrix.of (fun i j =>
      g (u x) (mfderiv 𝓘(ℝ,R5) (𝓡 5) u x (frame5 i))
        (mfderiv 𝓘(ℝ,R5) (𝓡 5) u x (frame5 j))) := by
    ext i j
    rw [gram5,Matrix.gram_apply,Matrix.of_apply,plot u x (hg x hx),plot u x (hg x hx),g]
  simp only [wt,density,eq]

theorem normvol : (ν univ).toReal / π^3 = 1 := by
  change ν.real univ / π^3 = 1
  rw [ν,surface,div_self (by positivity)]

theorem degreeOne : IsAlgebraic ℚ ((ν univ).toReal / π^3) ∧
    Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = 1 := by
  rw [normvol]
  have h : ℚ⟮(1:ℝ)⟯ = ⊥ :=
    bot_unique (IntermediateField.adjoin_le_iff.mpr (singleton_subset_iff.mpr (one_mem _)))
  rw [h,IntermediateField.finrank_bot]
  exact ⟨isAlgebraic_one,rfl⟩

theorem direction_eq : b = direction ![1/3,1/3] := by
  funext i
  fin_cases i <;> norm_num [b,direction]

def RoundGeometry : Prop :=
  Nonempty S ∧ CompactSpace S ∧ ConnectedSpace S ∧ T2Space S ∧ SecondCountableTopology S ∧
  IsManifold (𝓡 5) ∞ S ∧ ContMDiff (𝓡 5) 𝓘(ℝ,E) ∞ (Subtype.val : S → E) ∧
  (∀ x : S, (∀ u v, g x u v = g x v u) ∧ (∀ u, u ≠ 0 → 0 < g x u u) ∧
    (∀ u v w, g x u (v+w) = g x u v + g x u w) ∧
    (∀ u v (a : ℝ), g x u (a • v) = a*g x u v)) ∧
  (∀ (u : R5 → ↥S) (x : R5), ContMDiffAt 𝓘(ℝ,R5) (𝓡 5) ∞ u x → ∀ v w : R5,
    ContDiffAt ℝ ∞ (fun z => ⟪fderiv ℝ (Subtype.val ∘ u) z v,fderiv ℝ (Subtype.val ∘ u) z w⟫_ℝ) x ∧
    ⟪fderiv ℝ (Subtype.val ∘ u) x v,fderiv ℝ (Subtype.val ∘ u) x w⟫_ℝ =
    g (u x) (mfderiv 𝓘(ℝ,R5) (𝓡 5) u x v) (mfderiv 𝓘(ℝ,R5) (𝓡 5) u x w)) ∧
  (∀ x : S, (∀ v, form x.val (embed x v) = contact x v) ∧
    (∀ u v, (fderiv ℝ form x.val (embed x u)) (embed x v) -
      (fderiv ℝ form x.val (embed x v)) (embed x u) = dcontact x u v) ∧
    (∀ u, contact x u = 0 → u ≠ 0 → ∃ v, contact x v = 0 ∧ 0 < dcontact x u v) ∧
    contact x (reeb x) = 1 ∧ (∀ v, dcontact x (reeb x) v = 0) ∧
    embed x (reeb x) = Complex.I • x.val) ∧
  (∀ (x : S) (y w : T x), (∃! B, Riemann x y w B) ∧
    ∀ B, Riemann x y w B → LinearMap.trace ℝ (T x) B = 4*g x y w) ∧
  ∀ (u : R5 → ↥S) (V : Set R5), MeasurableSet V →
    (∀ x ∈ V, MDifferentiableAt 𝓘(ℝ,R5) (𝓡 5) u x) → InjOn u V →
    ∀ (B : Set ↥S), MeasurableSet B → u '' V = B →
      ν B = ∫⁻ x in V, density u x

def RoundCone : Prop :=
  (∀ (r : pos) (x : S), radial (r.val,x) = (delta (r,x)).val) ∧
  (∀ (p : ℝ × ↥S) (u v : TangentSpace PC p), ⟪mvfderiv PC radial p u,mvfderiv PC radial p v⟫_ℝ =
      (u.1 : ℝ)*(v.1 : ℝ) + p.1^2 * g p.2 u.2 v.2) ∧
  (∀ u v : E, J (J u) = -u ∧ ⟪J u,J v⟫_ℝ = ⟪u,v⟫_ℝ) ∧
  (∀ (p : E) (X Y Z : E → E), DifferentiableAt ℝ Y p → DifferentiableAt ℝ Z p →
    flat X Y p - flat Y X p = bracket X Y p ∧
    fderiv ℝ (fun t => ⟪Y t,Z t⟫_ℝ) p (X p) = ⟪flat X Y p,Z p⟫_ℝ + ⟪Y p,flat X Z p⟫_ℝ) ∧
  (∀ (X Y : E → E) (x : E), DifferentiableAt ℝ Y x → flat X (J ∘ Y) x = J (flat X Y x)) ∧
  ∀ (p : E) (X Y Z : E → E), DifferentiableAt ℝ X p → DifferentiableAt ℝ Y p → ContDiffAt ℝ 2 Z p →
    flat X (flat Y Z) p - flat Y (flat X Z) p - flat (bracket X Y) Z p = 0

def RoundTorus : Prop :=
  Function.Injective action ∧
  (∀ t s p, action (t+s) p = action t (action s p)) ∧
  (∀ p, action 0 p = p) ∧ Function.Surjective radians ∧
  (∀ v, (∀ x, action (radians v) x = x) ↔ ∀ i, ∃ k : ℤ, v i = 2*π*k) ∧
  ContMDiff ((𝓘(ℝ,Space)).prod (𝓡 5)) (𝓡 5) ∞
    (fun p : Space × ↥S => action (radians p.1) p.2) ∧
  (∀ t (x : S), AnalyticAt ℂ (rotate t) x.val ∧
    (∀ u v, g (act t x) (push t x u) (push t x v) = g x u v) ∧
    push t x (reeb x) = reeb (act t x) ∧
    (∀ u, contact (act t x) (push t x u) = contact x u) ∧
    (∀ r : pos, (delta (r,act t x)).val = rotate t (delta (r,x)).val)) ∧
  (∀ a x, HasDerivAt (fun s : ℝ => rotate (radians (s • a)) x) (J (D a x)) 0 ∧
    ∀ u : E, ⟪J (J (D a x)),u⟫_ℝ = -fderiv ℝ (moment a) x u) ∧
  (∀ x, moment b x = ‖x‖^2/2 ∧ (moment b x = 1/2 ↔ x ∈ S)) ∧
  b = direction ![1/3,1/3] ∧
  ∀ (x : S) (t : ℝ), HasDerivAt (fun s : ℝ => (act (radians (s • b)) x).val)
    (embed (act (radians (t • b)) x) (reeb (act (radians (t • b)) x))) t

theorem geometry : RoundGeometry := by
  obtain ⟨a,c,d,e,f,h,i⟩ := smooth
  exact ⟨a,c,d,e,f,h,i,metric,smooth_metric,fun x =>
    ⟨restrict_form x,exterior x,horizontal x,(Reeb x).1,(Reeb x).2,generator x⟩,einstein,gram⟩

theorem kaehler : RoundCone :=
  ⟨extend,split,fun u v => ⟨J2 u,Jiso u v⟩,flatmetric,parallel,flatness⟩

theorem torus : RoundTorus := by
  obtain ⟨a,c,d,e,f⟩ := group
  refine ⟨a,c,d,e,f,action_smooth,fun t x => ⟨analytic t _,toric t x⟩,
    fun y x => ⟨phase y x,hamilton y x⟩,cutoff,direction_eq,?_⟩
  intro x t
  rw [generator]
  exact flowDerivative x t

theorem round :
    RoundGeometry ∧ RoundCone ∧ RoundTorus ∧ SimplyConnectedSpace S ∧ P2Link.betti S 0 ∧
    ν.real univ = π^3 ∧ (ν univ).toReal / π^3 = 1 ∧
    IsAlgebraic ℚ ((ν univ).toReal / π^3) ∧ Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = 1 :=
  ⟨geometry,kaehler,torus,topology.1,topology.2,surface,normvol,degreeOne⟩

#check density
#print axioms density
#check gram
#print axioms gram
#check normvol
#print axioms normvol
#check degreeOne
#print axioms degreeOne
#check direction_eq
#print axioms direction_eq
#check RoundGeometry
#print axioms RoundGeometry
#check RoundCone
#print axioms RoundCone
#check RoundTorus
#print axioms RoundTorus
#check geometry
#print axioms geometry
#check kaehler
#print axioms kaehler
#check torus
#print axioms torus
#check round
#print axioms round
#check ν
#print axioms ν
end Fwd.Round
