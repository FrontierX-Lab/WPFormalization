import Papers.WP.Proof.Local.BorderedSource.ReferenceNonperipheralAxes
import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveStabilizer
import Papers.WP.Proof.Geometry.HyperbolicClassification
import Papers.WP.Proof.Local.GenuineCutModuli.Objects

/-! The original complete marked source reads each reference cut's length
from the identical raw holonomy and the actual displacement infimum. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.FN
open WP.V5.Local.Joint WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial.Classification

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    (C : BorderedWP.ZeroSliceIdentification P)

/-- Evaluate the actual physical length on the complete marked zero slice. -/
def markedReferencePhysicalLength (b : Deck R.val) (x : MarkedClass P) : ℝ :=
  referenceCutLength b (markedToReferenceCutCover b (C.marked.symm x))

@[simp] theorem markedReferencePhysicalLength_zero_rep (b : Deck R.val)
    (rho : BorderedWP.MarkedRepresentation P (fun _ => 0)) :
    markedReferencePhysicalLength C b (C.marked (BorderedWP.toMarkedClass rho)) =
      physicalLength (rho.val.hom b) := by
  unfold markedReferencePhysicalLength
  rw [C.marked.symm_apply_apply, markedToReferenceCutCover_toMarkedClass]
  rfl

/-- The raw physical lengths are Borel on the same original complete marked
quotient used by the source WP charts. -/
theorem measurable_markedReferencePhysicalLength (b : Deck R.val) :
    Measurable (markedReferencePhysicalLength C b) :=
  (referenceCutLength_measurable b).comp
    ((isQuotientMap_markedToReferenceCutCover b).continuous.measurable.comp C.marked.symm.continuous.measurable)

private theorem physicalLength_pos_of_axial {b : PSL2} (hb : IsAxial b) : 0 < physicalLength b := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective b
  have hA := (isAxial_mk_iff A).mp hb
  change 0 < WP.Geometry.HyperbolicModel.Axial.translationLength A
  rw [translationLength_eq_arcosh A hA]
  exact mul_pos (by norm_num) (Real.arcosh_pos (by linarith))

/-- Reference primitive axial words stay positive in the actual marked image. -/
theorem markedReferencePhysicalLength_pos (l : SL2Lift (Deck R.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (a : PSLAxis R.val) (x : MarkedClass P) :
    0 < markedReferencePhysicalLength C a.deck x := by
  have hx : C.marked.symm x ∈ Set.range (BorderedWP.toMarkedClass (P := P) (L := fun _ => 0)) := by
    obtain ⟨rho, hrho⟩ := Quot.exists_rep (C.marked.symm x)
    exact ⟨rho, hrho⟩
  obtain ⟨rho, hrho⟩ := hx
  have he : C.marked (BorderedWP.toMarkedClass rho) = x :=
    (congrArg C.marked hrho).trans (C.marked.apply_symm_apply x)
  rw [← he, markedReferencePhysicalLength_zero_rep]
  exact physicalLength_pos_of_axial (marked_reference_axis_is_axial rho l a)

/-- The ordered length face used by the exact original physical cut formula. -/
def markedReferenceLengths {r : ℕ} (l : SL2Lift (Deck R.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (b : Fin r → PSLAxis R.val) (x : MarkedClass P) :
    PositiveLengths r :=
  ⟨fun i => markedReferencePhysicalLength C (b i).deck x,
    fun i => markedReferencePhysicalLength_pos C l (b i) x⟩

theorem measurable_markedReferenceLengths {r : ℕ} (l : SL2Lift (Deck R.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (b : Fin r → PSLAxis R.val) :
    Measurable (markedReferenceLengths C l b) :=
  Measurable.subtype_mk (measurable_pi_iff.mpr fun i => measurable_markedReferencePhysicalLength C (b i).deck)

end WP.V5.GenuineChildCut
