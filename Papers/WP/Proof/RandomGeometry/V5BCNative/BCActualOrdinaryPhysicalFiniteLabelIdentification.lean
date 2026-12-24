import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalKestenLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalPatchVisits

/-! The finite ordinary tree and the original infinite source use the
same signed angular label of the actual selected black port. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot HeadBlob FiniteForestCoding BoundaryPayload
open WP.V5.Brownian.BC.Geometry

/-- Mark the actual black child of the retained root using precisely its
native root angles and its own retained port. -/
def actualOrdinaryMarkedPhysicalChild (r : OrdinaryRootForest)
    (j : OrdinaryRootBlackSlot r.1.1 r.1.2) : BlackMutantRootSeed :=
  ⟨ordinaryRootTagPatch r.1, r.2.1, ordinaryRootOutgoingBlackPortEquiv r.1 j⟩

/-- The measured black-port label in the finite original tree equals the
same physical mark when read on the retained angular patch alone. -/
theorem actualOrdinary_black_child_label_eq_markedRoot (t : StrictFiniteTree (Real.pi / 2)) :
    let r := ordinaryRootReadout t.val
    ∀ j : OrdinaryRootBlackSlot r.1.1 r.1.2,
      ((trace (.inl t.val) (ordinaryRootBlackChildAddress r j)).map Prod.snd).getD 0 =
        actualBlackMutantPhysicalLabelIncrement (actualOrdinaryMarkedPhysicalChild r j) := by
  intro r j
  let a := ordinaryRootBlackChildAddress r j
  let P : FiniteTree := ⟨r.1.1, r.2.1⟩
  have hA : actualBlackMutantPhysicalAddress (actualOrdinaryMarkedPhysicalChild r j) = a := by
    unfold actualBlackMutantPhysicalAddress actualOrdinaryMarkedPhysicalChild a
    rw [ordinaryRootOutgoingBlackPortEquiv_apply_val]
    rfl
  have hFill := actual_ordinary_root_contour_fill t
  change filledAngleTree r.1.1 r.2.1 (fun j => (ordinaryRootContourChildren r j).getD .nil) =
    decode t.val.1 t.val.2 at hFill
  have hTrace := traceFrom_filledAngleTree_leaf (.inl t.val) r.1.1 r.2.1
    (fun j => (ordinaryRootContourChildren r j).getD .nil) j.val 0
  change traceFrom (.inl t.val) (.finite (filledAngleTree r.1.1 r.2.1
      (fun j => (ordinaryRootContourChildren r j).getD .nil)), 0) a =
    (traceFrom (.inl t.val) (.finite (decode P.1 P.2), 0) a).map _ at hTrace
  rw [hFill, traceFrom_finite_sameCode (.inl t.val) (.inl P)] at hTrace
  change trace (.inl t.val) a = (trace (.inl P) a).map _ at hTrace
  unfold actualBlackMutantPhysicalLabelIncrement
  rw [hA, hTrace, Option.map_map]
  rfl

end WP.V5.Brownian.BC.OrdinaryOffspring
