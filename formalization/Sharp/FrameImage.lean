import Sharp.FrameCoords
import Sharp.FrameMap

/-! The inverse formulas give field membership via their naturality. -/
noncomputable section
namespace Sharp.Frame
open RoundTwo.Gen
variable {m : ℕ} {R S : Type} [Field R] [Field S] (f : R →+* S)

def mapped (q : Tuple m R) : Tuple m S := fun i => Prod.map f f (q i)

theorem map_line (v w : V R) :
    Prod.map f f (line v w) = line (Prod.map f f v) (Prod.map f f w) := by
  simp [line,det]

theorem map_vertices (q : Tuple m R) : mapped f (verticesOf q) = verticesOf (mapped f q) := by
  funext j
  exact map_line _ _ _

theorem map_raw (r : Tuple m R) (j : Index m) :
    Prod.map f f (raw r j) = raw (mapped f r) j := by
  simp [raw,origin,first,second,mapped,undo,det]

theorem map_encodePair (r : Tuple m R) (D : R) (j : Index m) :
    Prod.map f f (encodePair r D j) = encodePair (mapped f r) (f D) j := by
  simp only [encodePair,← map_raw]
  split_ifs <;> apply Prod.ext <;> simp [origin,first,second,mapped]

theorem map_encode (r : Tuple m R) (D : R) :
    f ∘ encode r D = encode (mapped f r) (f D) := by
  funext i
  rcases i with ⟨i,b⟩
  cases b
  · exact congrArg Prod.fst (map_encodePair f r D i)
  · exact congrArg Prod.snd (map_encodePair f r D i)

theorem map_recover (q : Tuple m R) :
    f ∘ recover q = recover (mapped f q) := by
  rw [recover,decode,map_encode,map_prodX,map_encode,map_one,map_vertices]
  rfl

variable {L : Type} [Field L] [Algebra ℚ L]

theorem recover_mem (q : Tuple m L) (i : Label m) :
    recover q i ∈ IntermediateField.adjoin ℚ (Set.range (flat q)) := by
  let T := IntermediateField.adjoin ℚ (Set.range (flat q))
  have mem (j : Label m) : flat q j ∈ T :=
    IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩
  let t : Tuple m T := fun j => (⟨(q j).1,mem (j,false)⟩,⟨(q j).2,mem (j,true)⟩)
  let f' := T.toSubfield.subtype
  have he : mapped f' t = q := by
    funext j
    rfl
  have hi := congrFun (map_recover f' t) i
  rw [he] at hi
  rw [← hi]
  exact (recover t i).property

end Sharp.Frame
