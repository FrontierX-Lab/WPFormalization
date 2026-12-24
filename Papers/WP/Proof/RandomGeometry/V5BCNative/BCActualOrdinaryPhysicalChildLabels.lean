import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalChildAddress

/-! The actual signed label of a retained ordinary child initializes the
original relative label trace of its entire physical descendant tree. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry HeadBlob BoundaryPayload CyclicReroot

/-- Shifting the inherited label of a genuine finite trace adds the same
shift to every later valid endpoint and preserves the endpoint state. -/
theorem traceFrom_finite_label_shift (c : Code) (T : AngleTree) (p : List Bool) (a b : ℝ) :
    traceFrom c (.finite T, a + b) p =
      (traceFrom c (.finite T, b) p).map (fun z => (z.1, a + z.2)) := by
  induction p generalizing T b with
  | nil => rfl
  | cons e p ih =>
    cases T with
    | nil =>
      simp only [traceFrom, List.foldl_cons, nextState, Option.bind_some, Option.map_none]
      rw [List.foldl_fixed' (fun _ => rfl)]
      rfl
    | node α L R =>
      cases e
      · simpa only [traceFrom, List.foldl_cons, Option.bind_some, nextState,
          Bool.false_eq_true, ite_false, Option.map_some, add_assoc] using
          ih L (b + leftLabelIncrement α.1 α.2)
      · simpa only [traceFrom, List.foldl_cons, Option.bind_some, nextState,
          ite_true, Option.map_some, add_assoc] using
          ih R (b + rightLabelIncrement α.1 α.2)

namespace OrdinaryOffspring

/-- The whole actual physical trace at the black child's address preserves
the genuine finite child state and records its original signed label. -/
theorem actualOrdinary_black_child_trace (t : StrictFiniteTree (Real.pi / 2)) :
    let r := ordinaryRootReadout t.val
    ∀ j : OrdinaryRootBlackSlot r.1.1 r.1.2, ∃ Z : ℝ,
      trace (.inl t.val) (ordinaryRootBlackChildAddress r j) =
        some (.finite (decode (r.2.2 j).1 (r.2.2 j).2), Z) := by
  intro r j
  let p := ordinaryRootBlackChildAddress r j
  have hTree := actual_ordinary_child_at_physical_address t j
  have hProj := projectTraceTree_trace t.val p
  rw [show treeAfter (decode t.val.1 t.val.2) p =
    some (decode (r.2.2 j).1 (r.2.2 j).2) from hTree] at hProj
  cases hTrace : trace (.inl t.val) p with
  | none => simp [hTrace, projectTraceTree, finiteStateTree] at hProj
  | some z =>
    rcases z with ⟨s, L⟩
    cases s with
    | spine k => simp [hTrace, projectTraceTree, finiteStateTree] at hProj
    | finite U =>
      simp only [hTrace, projectTraceTree, finiteStateTree, Option.bind_some,
        Option.some.injEq] at hProj
      exact ⟨L, congrArg (fun W => some (TraceState.finite W, L)) hProj⟩

/-- The same black child in the original complete physical tree carries
its relative signed label process shifted by the actual incoming label. -/
theorem actualOrdinary_black_child_signed_label (t : StrictFiniteTree (Real.pi / 2)) :
    let r := ordinaryRootReadout t.val
    ∀ (j : OrdinaryRootBlackSlot r.1.1 r.1.2) (p : List Bool),
      ValidAddress (.inl (r.2.2 j)) p →
      ((trace (.inl t.val) (ordinaryRootBlackChildAddress r j ++ p)).map Prod.snd).getD 0 =
        ((trace (.inl t.val) (ordinaryRootBlackChildAddress r j)).map Prod.snd).getD 0 +
          ((trace (.inl (r.2.2 j)) p).map Prod.snd).getD 0 := by
  intro r j p hp
  obtain ⟨Z, hTrace⟩ := actualOrdinary_black_child_trace t j
  have hConcat := HeadBlob.trace_append (.inl t.val) (ordinaryRootBlackChildAddress r j) p _ hTrace
  have hShift := traceFrom_finite_label_shift (.inl t.val)
    (decode (r.2.2 j).1 (r.2.2 j).2) p Z 0
  have hSame := traceFrom_finite_sameCode (.inl t.val) (.inl (r.2.2 j))
    (decode (r.2.2 j).1 (r.2.2 j).2) 0 p
  rw [add_zero, hSame] at hShift
  change _ = (trace (.inl (r.2.2 j)) p).map _ at hShift
  rw [hConcat, hShift, hTrace]
  cases hChild : trace (.inl (r.2.2 j)) p with
  | none => simp [ValidAddress, hChild] at hp
  | some z => rfl

end OrdinaryOffspring
end WP.V5.Brownian.BC
