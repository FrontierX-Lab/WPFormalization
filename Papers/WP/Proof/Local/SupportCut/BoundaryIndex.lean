import Papers.WP.Proof.Local.SupportCut.SourceRead
import Mathlib.Data.Fintype.EquivFin

/-! The geometric cut DEDUPLICATES actual ambient primitive boundary images.
The original intrinsic formal slots remain Fin Q.model.boundaries. No slot is
identified merely to simplify a later coefficient. -/

noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.SupportCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
variable {B : BorderedGeometry.{u,v}} (Q : IntrinsicPiece B)

def boundaryClasses : Finset B.curves.Primitive :=
  Finset.univ.image (fun j => Q.primitiveProjection (Q.boundary.curve j))

def boundarySlot (j : Fin Q.model.boundaries) : boundaryClasses Q :=
  ⟨Q.primitiveProjection (Q.boundary.curve j), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩

def boundaryClass (i : Fin (boundaryClasses Q).card) : B.curves.Primitive :=
  ((boundaryClasses Q).equivFin.symm i).val

theorem boundaryClass_mem (i : Fin (boundaryClasses Q).card) :
    boundaryClass Q i ∈ boundaryClasses Q := ((boundaryClasses Q).equivFin.symm i).property

theorem boundaryClass_injective : Function.Injective (boundaryClass Q) := by
  intro i j he
  apply (boundaryClasses Q).equivFin.symm.injective
  exact Subtype.ext he

theorem boundaryClass_exists_slot (i : Fin (boundaryClasses Q).card) :
    ∃ j : Fin Q.model.boundaries,
      Q.primitiveProjection (Q.boundary.curve j) = boundaryClass Q i := by
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (boundaryClass_mem Q i)
  exact ⟨j, hj⟩

/-- Every original formal side retains its own slot; the map to the
deduplicated geometric cut can have repeated values. -/
def slotToCutEdge (j : Fin Q.model.boundaries) : Fin (boundaryClasses Q).card :=
  (boundaryClasses Q).equivFin (boundarySlot Q j)

@[simp] theorem boundaryClass_slotToCutEdge (j : Fin Q.model.boundaries) :
    boundaryClass Q (slotToCutEdge Q j) = Q.primitiveProjection (Q.boundary.curve j) := by
  unfold boundaryClass slotToCutEdge
  rw [Equiv.symm_apply_apply]
  rfl

theorem slotToCutEdge_surjective : Function.Surjective (slotToCutEdge Q) := by
  intro i
  obtain ⟨j, hj⟩ := boundaryClass_exists_slot Q i
  refine ⟨j, boundaryClass_injective Q ?_⟩
  rw [boundaryClass_slotToCutEdge, hj]

theorem boundarySlot_exists_class (j : Fin Q.model.boundaries) :
    ∃ i : Fin (boundaryClasses Q).card,
      boundaryClass Q i = Q.primitiveProjection (Q.boundary.curve j) := by
  refine ⟨(boundaryClasses Q).equivFin (boundarySlot Q j), ?_⟩
  change ((boundaryClasses Q).equivFin.symm ((boundaryClasses Q).equivFin (boundarySlot Q j))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

def boundaryAxes (h : DeckRegularity B.surface) :
    Fin (boundaryClasses Q).card → PSLAxis (sourceGroup B.surface h) :=
  fun i => sourceCurveAxis B.surface B.curves h (boundaryClass Q i)

end WP.V5.Local.SupportCut
