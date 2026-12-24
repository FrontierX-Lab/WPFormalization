import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSlice
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualBorderedMarkingAction

/-! The actual zero slice transports the original marked FN chart,
its physical twists, and the reference mapping class action on the same
represented holonomies. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.BorderedWP

open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : FN.PeripheralSystem R.val n}
  {D : FN.ReferencePants R P g}

private def zeroSliceRepresentatives (P : FN.PeripheralSystem R.val n) :
    MarkedRepresentation P (fun _ => 0) ≃ FN.MarkedRepresentation P where
  toFun ρ := ⟨ρ.val,(actual_zero_mixedAdmissible_iff P ρ.val).mp ρ.property⟩
  invFun ρ := ⟨ρ.val,(actual_zero_mixedAdmissible_iff P ρ.val).mpr ρ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The original cusp FN chart gives exactly the physical fixed-boundary
chart on the identified zero slice. -/
def actualZeroSliceCoordinates (F : FN.ClassicalFNCoordinates D) :
    ClassicalFNCoordinates D (fun _ => 0) where
  physicalTwists ρ i t := by
    let e := zeroSliceRepresentatives P
    obtain ⟨σ,hTwist,hUnique⟩ := F.physicalTwists (e ρ) i t
    refine ⟨e.symm σ,hTwist,fun τ hτ => e.injective ?_⟩
    rw [e.apply_symm_apply]
    exact hUnique (e τ) hτ
  chart := (actualZeroSliceIdentification P).marked.trans F.chart
  actualLength ρ i := F.actualLength (zeroSliceRepresentatives P ρ) i
  actualTwist ρ σ i t h := F.actualTwist
    (zeroSliceRepresentatives P ρ) (zeroSliceRepresentatives P σ) i t h

/-- The complete cusp chart is recovered from a physical mixed chart with
all external lengths equal to zero, on the same represented holonomies. -/
def cofiniteCoordinatesOfActualZeroSlice (F : ClassicalFNCoordinates D (fun _ => 0)) :
    FN.ClassicalFNCoordinates D where
  physicalTwists ρ i t := by
    let e := zeroSliceRepresentatives P
    obtain ⟨σ,hTwist,hUnique⟩ := F.physicalTwists (e.symm ρ) i t
    refine ⟨e σ,hTwist,fun τ hτ => e.symm.injective ?_⟩
    rw [e.symm_apply_apply]
    exact hUnique (e.symm τ) hτ
  chart := (actualZeroSliceIdentification P).marked.symm.trans F.chart
  actualLength ρ i := F.actualLength ((zeroSliceRepresentatives P).symm ρ) i
  actualTwist ρ σ i t h := F.actualTwist
    ((zeroSliceRepresentatives P).symm ρ) ((zeroSliceRepresentatives P).symm σ) i t h

/-- Passing to the cusp chart and back recovers the same marked coordinate map. -/
theorem actualZeroSliceCoordinates_cofinite_chart (F : ClassicalFNCoordinates D (fun _ => 0)) :
    (actualZeroSliceCoordinates (cofiniteCoordinatesOfActualZeroSlice F)).chart = F.chart := by
  apply Homeomorph.ext
  intro x
  exact congrArg F.chart ((actualZeroSliceIdentification P).marked.symm_apply_apply x)

/-- The marked quotient identification intertwines the same original
inverse precomposition actions. -/
theorem actual_zero_slice_marking_action
    (M : GeometricMarkingGroup P) (a : MappingClass P M)
    (x : MarkedClass P (fun _ => 0)) :
    (actualZeroSliceIdentification P).marked
      (move P (fun _ => 0) (actualBorderedInversePrecompositionAction P (fun _ => 0) M) a x) =
      WPSource.move P (WPSource.actualInversePrecompositionAction P M) a
        ((actualZeroSliceIdentification P).marked x) := by
  have hSurj : Function.Surjective (mappingClassOf P M) := by
    let : M.inner.Normal := M.inner_normal
    exact QuotientGroup.mk'_surjective M.inner
  obtain ⟨b,rfl⟩ := hSurj a
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
  let B := actualBorderedInversePrecompositionAction P (fun _ => 0) M
  let C := WPSource.actualInversePrecompositionAction P M
  let Z := actualZeroSliceIdentification P
  change Z.marked (B.action.smul (mappingClassOf P M b) (toMarkedClass ρ)) =
    C.action.smul (mappingClassOf P M b) (Z.marked (toMarkedClass ρ))
  rw [B.on_representatives, Z.marked_rep, Z.marked_rep, C.on_representatives]
  rfl

end WP.V5.Local.BorderedWP
