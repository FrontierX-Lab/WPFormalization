import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalStability.Frame

/-! Deterministic finite-context stability after a TRUE original cut. No
probabilistic stopping time or child-independence premise is present. -/
noncomputable section
namespace WP.V5.Brownian.BC.TerminalStability
open Common WP.V5.Brownian.BC.Geometry ComponentPruning

abbrev Context := WP.V5.BC.PrefixContext (ℝ×ℝ)

/-- Some real incoming edge on the fixed original context path is cut.
Every test uses the original complete child substituted in that context. -/
def HasCut : Context → AngleTree → Prop :=
  WP.V5.BC.PrefixContext.rec (fun _ => False)
    (fun ab _sibling rest I u => cutAt ab.1 (rest.plug u) ∨ I u)
    (fun ab _sibling rest I u => cutAt ab.2 (rest.plug u) ∨ I u)

theorem incoming_context_iff (c : Context) (u v : AngleTree)
    (hi : incomingNonobtuse u ↔ incomingNonobtuse v) :
    incomingNonobtuse (c.plug u) ↔ incomingNonobtuse (c.plug v) := by
  cases c with
  | hole => exact hi
  | left ab sibling rest => rfl
  | right ab sibling rest => rfl

theorem cutAt_context_iff (c : Context) (u v : AngleTree) (a : ℝ)
    (hi : incomingNonobtuse u ↔ incomingNonobtuse v) :
    cutAt a (c.plug u) ↔ cutAt a (c.plug v) :=
  and_congr Iff.rfl (incoming_context_iff c u v hi)

/-- Equality of the COMPLETE coloured/angle crop frame, not merely a count
or an unlabelled skeleton. All unchanged sibling subtrees are the original
stored ones. A cut descendant's payload remains in each ORIGINAL crop. -/
theorem context_coloured_crop_stable (c : Context) (u v : AngleTree)
    (hi : incomingNonobtuse u ↔ incomingNonobtuse v) (hc : HasCut c u) :
    eraseBlack (crop (c.plug u))=eraseBlack (crop (c.plug v)) := by
  classical
  induction c with
  | hole => exact False.elim hc
  | left ab sibling rest ih =>
    have he := cutAt_context_iff rest u v ab.1 hi
    change eraseBlack (.cubic ab
      (if cutAt ab.1 (rest.plug u) then .blackLeaf (rest.plug u) else crop (rest.plug u))
      (if cutAt ab.2 sibling then .blackLeaf sibling else crop sibling))=_
    change CroppedTree.cubic ab
      (eraseBlack (if cutAt ab.1 (rest.plug u) then .blackLeaf (rest.plug u) else crop (rest.plug u)))
      (eraseBlack (if cutAt ab.2 sibling then .blackLeaf sibling else crop sibling))=
      CroppedTree.cubic ab
      (eraseBlack (if cutAt ab.1 (rest.plug v) then .blackLeaf (rest.plug v) else crop (rest.plug v)))
      (eraseBlack (if cutAt ab.2 sibling then .blackLeaf sibling else crop sibling))
    by_cases hu : cutAt ab.1 (rest.plug u)
    · rw [ite_eq_left hu,ite_eq_left (he.mp hu)]
      rfl
    · have hv : ¬cutAt ab.1 (rest.plug v) := fun h => hu (he.mpr h)
      rw [ite_eq_right hu,ite_eq_right hv]
      apply congrArg (fun q => CroppedTree.cubic ab q
        (eraseBlack (if cutAt ab.2 sibling then .blackLeaf sibling else crop sibling)))
      exact ih (hc.resolve_left hu)
  | right ab sibling rest ih =>
    have he := cutAt_context_iff rest u v ab.2 hi
    change eraseBlack (.cubic ab
      (if cutAt ab.1 sibling then .blackLeaf sibling else crop sibling)
      (if cutAt ab.2 (rest.plug u) then .blackLeaf (rest.plug u) else crop (rest.plug u)))=_
    change CroppedTree.cubic ab
      (eraseBlack (if cutAt ab.1 sibling then .blackLeaf sibling else crop sibling))
      (eraseBlack (if cutAt ab.2 (rest.plug u) then .blackLeaf (rest.plug u) else crop (rest.plug u)))=
      CroppedTree.cubic ab
      (eraseBlack (if cutAt ab.1 sibling then .blackLeaf sibling else crop sibling))
      (eraseBlack (if cutAt ab.2 (rest.plug v) then .blackLeaf (rest.plug v) else crop (rest.plug v)))
    by_cases hu : cutAt ab.2 (rest.plug u)
    · rw [ite_eq_left hu,ite_eq_left (he.mp hu)]
      rfl
    · have hv : ¬cutAt ab.2 (rest.plug v) := fun h => hu (he.mpr h)
      rw [ite_eq_right hu,ite_eq_right hv]
      apply congrArg (fun q => CroppedTree.cubic ab
        (eraseBlack (if cutAt ab.1 sibling then .blackLeaf sibling else crop sibling)) q)
      exact ih (hc.resolve_left hu)

theorem context_skeleton_stable (c : Context) (u v : AngleTree)
    (hi : incomingNonobtuse u ↔ incomingNonobtuse v) (hc : HasCut c u) :
    skeleton (crop (c.plug u))=skeleton (crop (c.plug v)) := by
  have he := congrArg skeleton (context_coloured_crop_stable c u v hi hc)
  simpa only [skeleton_eraseBlack] using he

/-- Both genuine nonobtuse terminal children may have arbitrary full shapes
and coordinates. They need not be equal or have a common size. -/
theorem context_nonobtuse_terminals (c : Context) (u v : AngleTree)
    (hu : incomingNonobtuse u) (hv : incomingNonobtuse v) (hc : HasCut c u) :
    eraseBlack (crop (c.plug u))=eraseBlack (crop (c.plug v)) :=
  context_coloured_crop_stable c u v (iff_of_true hu hv) hc

end WP.V5.Brownian.BC.TerminalStability
