import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.CutDefinitions

/-! Literal spine addresses in the already fixed Code. Each direction is
chosen from the SAME stored Bool; all finite side trees remain untouched. -/
noncomputable section
open Set
namespace WP.V5.Brownian.BC.FirstCut
open Common WP.V5.Brownian.BC.Geometry VertexRoot

/-- Explicit Nat.rec avoids an execution-only recursive backend definition. -/
def spinePath (w : Spine 0) : ℕ → List Bool :=
  Nat.rec [] (fun i p => p ++ [!(w.val i).1])

def spineRelativeLabel (w : Spine 0) : ℕ → ℝ :=
  Nat.rec 0 (fun i L => L + stepLabelIncrement (w.val i))

def continuationPort (s : SpineStep) : Fin 3 := if s.1 then 1 else 2

theorem spinePath_zero (w : Spine 0) : spinePath w 0 = [] := rfl

theorem spinePath_succ (w : Spine 0) (i : ℕ) :
    spinePath w (i+1) = spinePath w i ++ [!(w.val i).1] := rfl

theorem spinePath_length (w : Spine 0) (i : ℕ) : (spinePath w i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [spinePath_succ,List.length_append,List.length_singleton,ih]

theorem spinePath_injective (w : Spine 0) : Function.Injective (spinePath w) := by
  intro i j h
  simpa only [spinePath_length] using congrArg List.length h

theorem trace_append_one (c : Code) (p : List Bool) (b : Bool) :
    trace c (p++[b]) = (trace c p).bind (fun q =>
      (nextState c b q.1).map (fun r => (r.1,q.2+r.2))) := by
  simp only [trace,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem nextState_continuation (w : Spine 0) (i : ℕ) :
    nextState (.inr w) (!(w.val i).1) (.spine i) =
      some (.spine (i+1),stepLabelIncrement (w.val i)) := by
  cases h : (w.val i).1 <;>
    simp [nextState,spineAngles,h,stepLabelIncrement,leftLabelIncrement,rightLabelIncrement,
      finiteType,continuationType,add_comm]

theorem trace_spinePath (w : Spine 0) (i : ℕ) :
    trace (.inr w) (spinePath w i) = some (.spine i,spineRelativeLabel w i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [spinePath_succ,trace_append_one,ih]
    simp only [Option.bind_some,nextState_continuation,Option.map_some]
    rfl

theorem valid_spinePath (w : Spine 0) (i : ℕ) : ValidAddress (.inr w) (spinePath w i) := by
  rw [ValidAddress,trace_spinePath]
  rfl

def spineVertex (w : Spine 0) (i : ℕ) : Vertex (.inr w) :=
  addressVertex (.inr w) (spinePath w i) (valid_spinePath w i)

theorem spineVertex_address (w : Spine 0) (i : ℕ) :
    (spineVertex w i).val = some (spinePath w i) := rfl

theorem spineVertex_angles (w : Spine 0) (i : ℕ) :
    vertexAngles (.inr w) (spineVertex w i) = some (spineAngles (w.val i)) := by
  change (trace (.inr w) (spinePath w i)).bind
    (fun q => nodeAngles (.inr w) q.1) = _
  rw [trace_spinePath]
  rfl

theorem spineVertex_injective (w : Spine 0) : Function.Injective (spineVertex w) := by
  intro i j h
  apply spinePath_injective w
  exact Option.some.inj (congrArg Subtype.val h)

/-- The continuation's actual parent port is1 on a LEFT continuation and2
on a RIGHT continuation; the child's actual incoming port is0. -/
theorem adjacent_spineVertices (w : Spine 0) (i : ℕ) :
    AdjacentSides (.inr w) (spineVertex w i) (continuationPort (w.val i))
      (spineVertex w (i+1)) 0 := by
  refine ⟨rfl,spinePath w (i+1),rfl,Or.inr ?_⟩
  refine ⟨spinePath w i,!(w.val i).1,spinePath_succ w i,rfl,?_⟩
  cases h : (w.val i).1 <;> simp [continuationPort,h]

end WP.V5.Brownian.BC.FirstCut
