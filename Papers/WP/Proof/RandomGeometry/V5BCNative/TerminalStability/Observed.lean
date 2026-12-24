import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalStability.Context

/-! The cut test's child root is itself in the fixed context. This is the
precise finite deterministic reason for the TWO-step observation window:
the final arbitrary terminal's incoming half-angle is never assumed. -/
noncomputable section
namespace WP.V5.Brownian.BC.TerminalStability
open Common WP.V5.Brownian.BC.Geometry ComponentPruning

def ObservedCut : Context → AngleTree → Prop :=
  WP.V5.BC.PrefixContext.rec (fun _ => False)
    (fun ab _sibling rest I u => (cutAt ab.1 (rest.plug u) ∧ rest≠.hole) ∨ I u)
    (fun ab _sibling rest I u => (cutAt ab.2 (rest.plug u) ∧ rest≠.hole) ∨ I u)

theorem incoming_fixed_context (c : Context) (hc : c≠.hole) (u v : AngleTree) :
    incomingNonobtuse (c.plug u) ↔ incomingNonobtuse (c.plug v) := by
  cases c with
  | hole => exact False.elim (hc rfl)
  | left ab sibling rest => rfl
  | right ab sibling rest => rfl

theorem cutAt_fixed_context (c : Context) (hc : c≠.hole) (u v : AngleTree) (a : ℝ) :
    cutAt a (c.plug u) ↔ cutAt a (c.plug v) :=
  and_congr Iff.rfl (incoming_fixed_context c hc u v)

/-- ARBITRARY real terminal subtrees. No common root-half-angle status,
positivity, size or probability law for either terminal is a premise. -/
theorem observed_coloured_crop_stable (c : Context) (u v : AngleTree) (hc : ObservedCut c u) :
    eraseBlack (crop (c.plug u))=eraseBlack (crop (c.plug v)) := by
  classical
  induction c with
  | hole => exact False.elim hc
  | left ab sibling rest ih =>
    have hn : rest≠.hole := by
      intro he
      rcases hc with h | h
      · exact h.2 he
      · rw [he] at h
        exact h
    have he := cutAt_fixed_context rest hn u v ab.1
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
      exact ih (hc.resolve_left (fun h => hu h.1))
  | right ab sibling rest ih =>
    have hn : rest≠.hole := by
      intro he
      rcases hc with h | h
      · exact h.2 he
      · rw [he] at h
        exact h
    have he := cutAt_fixed_context rest hn u v ab.2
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
      exact ih (hc.resolve_left (fun h => hu h.1))

theorem observed_skeleton_stable (c : Context) (u v : AngleTree) (hc : ObservedCut c u) :
    skeleton (crop (c.plug u))=skeleton (crop (c.plug v)) := by
  have he := congrArg skeleton (observed_coloured_crop_stable c u v hc)
  simpa only [skeleton_eraseBlack] using he

end WP.V5.Brownian.BC.TerminalStability
