import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRootOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryExplorationChildren

/-! The actual leaf count is the sum of the original root's red mark and
the actual leaf counts of its complete black subtrees. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

attribute [local instance] ordinaryRootBlackSlotFintype

open Classical in
private theorem ordinaryGraft_sum_redLeafCount (a : OrdinaryFiniteGraftShape) :
    (∑ j ∈ Finset.univ.filter (fun j : LeafNodeIndex a.skeleton => ¬ a.red ≠ some j),
      (a.children j).numLeaves) =
      redBit (ordinaryRootTagPatch ⟨a.skeleton, a.red⟩) := by
  classical
  obtain ⟨s, red, children, redNil⟩ := a
  cases red with
  | none => simp [redBit, ordinaryRootTagPatch]
  | some r =>
    have hFilter : (Finset.univ.filter (fun j : LeafNodeIndex s =>
        ¬ some r ≠ some j)) = {r} := by
      ext j
      simp [eq_comm]
    change (∑ j ∈ Finset.univ.filter (fun j : LeafNodeIndex s => ¬ some r ≠ some j),
      (children j).numLeaves) = 1
    rw [hFilter, Finset.sum_singleton, redNil r rfl]
    rfl

/-- Additivity for the original complete finite graft, including its
forced trivial red leaf. -/
theorem ordinaryGraft_numLeaves_eq_red_add_black (a : OrdinaryFiniteGraftShape) :
    a.full.numLeaves = redBit (ordinaryRootTagPatch ⟨a.skeleton, a.red⟩) +
      ∑ j : OrdinaryRootBlackSlot a.skeleton a.red, (a.children j.val).numLeaves := by
  classical
  let isBlack (j : LeafNodeIndex a.skeleton) := a.red ≠ some j
  let leaves (j : LeafNodeIndex a.skeleton) := (a.children j).numLeaves
  have hBlack : (∑ j ∈ Finset.univ.filter isBlack, leaves j) =
      ∑ j : OrdinaryRootBlackSlot a.skeleton a.red, leaves j.val :=
    Finset.sum_subtype _ (fun _ => by simp [isBlack]) _
  rw [OrdinaryFiniteGraftShape.full, graftLeafShapes_numLeaves]
  change (∑ j, leaves j) = _
  rw [← Finset.sum_filter_not_add_sum_filter Finset.univ isBlack leaves,
    hBlack, ordinaryGraft_sum_redLeafCount]

/-- The original strict angular tree's physical root readout preserves the
exact total number of leaves under its true black-child decomposition. -/
theorem ordinaryRootReadout_numLeaves_eq_red_add_black (t : StrictFiniteTree (Real.pi / 2)) :
    let r := ordinaryRootReadout t.val
    t.val.1.numLeaves = redBit (ordinaryRootTagPatch r.1) +
      ∑ j : OrdinaryRootBlackSlot r.1.1 r.1.2, (r.2.2 j).1.numLeaves := by
  dsimp only
  obtain ⟨a, ha⟩ := actualOrdinaryFiniteGraftFibre_cover t.val.1 t.val.2 t.property
  rw [show ordinaryRootReadout t.val = ordinaryRootReadoutAt t.val.1 a t.val.2 from
    ordinaryRootReadout_eq_on_fibre t.val.1 a t.val.2 ha]
  change t.val.1.numLeaves = redBit (ordinaryRootTagPatch ⟨a.val.skeleton, a.val.red⟩) +
      ∑ j : OrdinaryRootBlackSlot a.val.skeleton a.val.red, (a.val.children j.val).numLeaves
  exact (congrArg BinaryTree.numLeaves a.property).symm.trans
    (ordinaryGraft_numLeaves_eq_red_add_black a.val)

end WP.V5.Brownian.BC.OrdinaryOffspring
