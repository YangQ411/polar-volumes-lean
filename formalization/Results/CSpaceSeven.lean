import Results.CSpacePair
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution RealInnerProductSpace
set_option synthInstance.maxSize 7000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 260000
variable {V W : Set Z} {χ φ : Z → ℝ}


abbrev Change (V : Set Z) := Ambient V →L[ℝ] zeroSpace V
def Y (K : Z → Change V) (l : List Idx) : Change V := mixed l K 0

def Moved (χ : Z → ℝ) (K : Z → Change V) (u : Ambient V) : Prop :=
  ∀ᶠ h in 𝓝 (0:Z), ⇑((K h u).val none) =ᵐ[volume.restrict V]
    fun z => u none (move χ h z) - u none z

def Spatial (W : Set Z) (u : Scalar V) (l : List Idx) (v : Scalar V) : Prop :=
  ∀ φ, Test W φ → (∫ z in V, φ z * v z) =
    (-1:ℝ)^l.length * ∫ z in V, mixed l φ z * u z

variable {K : Z → Change V} {u : Ambient V}
theorem mass_spatial (ho : IsOpen V) (hw : W ⊆ V) (hc : Test V χ) (h1 : ∀ z ∈ W, χ z = 1)
    (hk : ContDiffAt ℝ 6 K 0) (hm : Moved χ K u) (l : List Idx)
    (hn : l ≠ []) (hl : l.length ≤ 6) :
    Spatial W (u none) l ((Y K l u).val none) := by
  intro φ ht
  let L := (readMass (liftTest hw ht)).comp (ContinuousLinearMap.apply ℝ (zeroSpace V) u)
  have he := (mixed_pair hk L ho (u none) ht
    (pairing_move ho hw hc h1 (u none) (fun h => K h u) hm ht) l hl).self_of_nhds
  change readMass (liftTest hw ht) (Y K l u) = _ at he
  simpa only [readMass_eq,hn,↓reduceIte,sub_zero,pairing_zero ho] using he

theorem grad_spatial (ho : IsOpen V) (hw : W ⊆ V) (hc : Test V χ) (h1 : ∀ z ∈ W, χ z = 1)
    (hk : ContDiffAt ℝ 6 K 0) (hm : Moved χ K u) (l : List Idx)
    (hn : l ≠ []) (hl : l.length ≤ 6) (i : Idx) :
    Spatial W (u none) (l ++ [i]) ((Y K l u).val (some i)) := by
  intro φ ht
  rw [zeroSpace_weak ho (Y K l u) φ (liftTest hw ht) i, mass_spatial ho hw hc h1 hk hm l
    hn hl _ (ht.partial i),mixed_add,List.length_append,List.length_singleton,pow_succ]
  unfold realGrad
  ring

theorem spatial_map (ho : IsOpen V) (hw : W ⊆ V) (hc : Test V χ) (h1 : ∀ z ∈ W, χ z = 1)
    (hk : ContDiffAt ℝ 6 K 0) (l : List Idx) :
    ∃ A : Ambient V →L[ℝ] Scalar V, ∀ u, Moved χ K u → l.length ≤ 7 →
      Spatial W (u none) l (A u) := by
  by_cases hn : l = []
  · subst l
    exact ⟨component none, fun u _ _ φ _ => by simp [mixed,component]⟩
  by_cases hl : l.length ≤ 6
  · exact ⟨((component none).comp (zeroSpace V).subtypeL).comp (Y K l),
      fun _ hm _ => mass_spatial ho hw hc h1 hk hm l hn hl⟩
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l i ih =>
    refine ⟨((component (some i)).comp (zeroSpace V).subtypeL).comp (Y K l), ?_⟩
    intro u hm h7
    simp only [List.length_append,List.length_singleton] at hl h7
    exact grad_spatial ho hw hc h1 hk hm l (by intro h; simp [h] at hl) (by omega) i

lemma finiteWords (n : ℕ) : {l : List Idx | l.length ≤ n}.Finite := by
  refine ((finite_le_nat n).biUnion (fun i _ => finite_range
    (fun t : Fin i → Idx => List.ofFn t))).subset ?_
  intro l hl
  exact mem_iUnion₂.mpr ⟨l.length,hl,l.get,List.ofFn_get l⟩

/-- A seven-derivative estimate with one constant shared by all coordinate
words and all inputs of a fixed elliptic correction family. Representatives
lie in L²(V), with distributional identities tested in the smaller W. -/
theorem spatial_seven (ho : IsOpen V) (hw : W ⊆ V) (hc : Test V χ)
    (h1 : ∀ z ∈ W, χ z = 1) (hk : ContDiffAt ℝ 6 K 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, Moved χ K u →
      ∀ l : List Idx, l.length ≤ 7 → ∃ v : Scalar V,
        Spatial W (u none) l v ∧ ‖v‖ ≤ C * ‖u‖ := by
  choose A hA using spatial_map ho hw hc h1 hk
  obtain ⟨B,hB⟩ := ((finiteWords 7).image (fun l => ‖A l‖)).bddAbove
  refine ⟨max 0 B,le_max_left _ _,fun u hm l hl => ⟨A l u,hA l u hm hl,?_⟩⟩
  exact ((A l).le_opNorm u).trans (mul_le_mul_of_nonneg_right
    ((hB (mem_image_of_mem _ hl)).trans (le_max_right _ _)) (norm_nonneg _))

#print axioms mass_spatial
#print axioms grad_spatial
#print axioms spatial_seven
end PolarVolumes.LocalLift.Sobolev.Dirichlet
