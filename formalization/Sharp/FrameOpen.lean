import Sharp.FrameCoords
import Sharp.FrameMap

/-! Domains for the birational parametrization. -/

noncomputable section
namespace Sharp.Frame
open RoundTwo.Gen
variable {m : ℕ} {R : Type} [Field R]

def Target (q : Tuple m R) : Prop :=
  goodLines q ∧ goodLines (verticesOf q) ∧
  det (first (verticesOf q)) (second (verticesOf q)) ≠ 0 ∧
  prodX (encode (verticesOf q) 1) ≠ 0

theorem from_source {s : Param m R} (hs : Regular s) :
    Target (row s) ∧ recover (row s) = s := by
  obtain ⟨hp,hq⟩ := regular_lines hs
  have hv : verticesOf (row s) = moved s := vertices_rows _ hp hq
  refine ⟨⟨hq,?_⟩,?_⟩
  · rw [hv,first_moved,second_moved,prod_moved hs.2.1]
    exact ⟨hp,hs.2.1,hs.1⟩
  · rw [recover,hv,decode_moved hs]

theorem from_target {q : Tuple m R} (hq : Target q) :
    Regular (recover q) ∧ row (recover q) = q := by
  obtain ⟨hl,hv,ha,hd⟩ := hq
  have hr : moved (recover q) = verticesOf q := moved_decode ha hd
  have he : rowsOf (moved (recover q)) = q := by rw [hr, rows_vertices _ hl hv]
  refine ⟨⟨?_,?_,?_,?_⟩,he⟩
  · rw [recover,decode,prod_encode]
    exact hd
  · rw [← first_moved,← second_moved,hr]
    exact ha
  · change goodLines (moved (recover q))
    rwa [hr]
  · apply regular_turn
    rwa [he]

def InverseLaws (m : ℕ) (R : Type) [Field R] : Prop :=
  (∀ s : Param m R, Regular s → Target (row s) ∧ recover (row s) = s) ∧
  (∀ q : Tuple m R, Target q → Regular (recover q) ∧ row (recover q) = q)

theorem inverse_laws (m : ℕ) (R : Type) [Field R] : InverseLaws m R :=
  ⟨fun _ => from_source, fun _ => from_target⟩

end Sharp.Frame
