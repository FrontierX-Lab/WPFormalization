import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTorusCuffMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalMeasuredAmbientCuffChange
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MeasuredCuffMarkingMeasure

/-! Actual elementary pants changes compose in the original marked WP
measure, and the endpoint comparison reads the literal marking action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.WPSource

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

/-- A genuine physical chart together with the original pants decomposition
whose actual marked cuffs and physical twists it records. -/
abbrev OriginalMarkedPantsChart (P : PeripheralSystem R.val n) (g : ℕ) (L : Fin n → ℝ) :=
  Σ D : ReferencePants R P g, MeasurablePhysicalFNCoordinates D L

/-- The actual A and S changes of a single interior cuff, with their
physical common cuffs and the original reduced crossing words. -/
inductive OriginalMarkedPantsMeasureMove :
    OriginalMarkedPantsChart P g L → OriginalMarkedPantsChart P g L → Prop where
  | fourEnded {C₀ C₁} (i : Fin (pantsDimension g n))
      (hTrace : ∀ j : {j // j ≠ i}, curveTrace (C₀.1.axis j.val) = curveTrace (C₁.1.axis j.val))
      (x y z : Deck R.val)
      (hxy : x*y = (C₀.1.axis i).deck ∨ x*y = (C₀.1.axis i).deck⁻¹)
      (hyz : y*z = (C₁.1.axis i).deck ∨ y*z = (C₁.1.axis i).deck⁻¹)
      (hOld : (y ∈ componentStabilizer (C₀.1.axis i) (C₀.1.sides i).left ∧
        z ∈ componentStabilizer (C₀.1.axis i) (C₀.1.sides i).right) ∨
        (y ∈ componentStabilizer (C₀.1.axis i) (C₀.1.sides i).right ∧
          z ∈ componentStabilizer (C₀.1.axis i) (C₀.1.sides i).left))
      (hNew : (y ∈ componentStabilizer (C₁.1.axis i) (C₁.1.sides i).left ∧
        x ∈ componentStabilizer (C₁.1.axis i) (C₁.1.sides i).right) ∨
        (y ∈ componentStabilizer (C₁.1.axis i) (C₁.1.sides i).right ∧
          x ∈ componentStabilizer (C₁.1.axis i) (C₁.1.sides i).left))
      (hy : ¬ Commute (C₀.1.axis i).deck y) (hz : ¬ Commute (C₀.1.axis i).deck z)
      (hx : ¬ Commute (C₁.1.axis i).deck x) (hy' : ¬ Commute (C₁.1.axis i).deck y) :
      OriginalMarkedPantsMeasureMove C₀ C₁
  | torus {C₀ C₁} (i : Fin (pantsDimension g n))
      (hTrace : ∀ j : {j // j ≠ i}, curveTrace (C₀.1.axis j.val) = curveTrace (C₁.1.axis j.val))
      (S : NonseparatingSides (C₀.1.sides i)) (T : NonseparatingSides (C₁.1.sides i))
      (hS : S.stableLetter = (C₁.1.axis i).deck ∨ S.stableLetter = (C₁.1.axis i).deck⁻¹)
      (hT : T.stableLetter = (C₀.1.axis i).deck ∨ T.stableLetter = (C₀.1.axis i).deck⁻¹) :
      OriginalMarkedPantsMeasureMove C₀ C₁

/-- The full marked measure remains the same along a finite sequence of
actual elementary physical pant changes. -/
theorem actual_marked_pants_path_preserves_measure
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {C₀ C₁ : OriginalMarkedPantsChart P g L}
    (hPath : Relation.ReflTransGen OriginalMarkedPantsMeasureMove C₀ C₁) :
    C₀.2.measure = C₁.2.measure := by
  induction hPath with
  | refl => rfl
  | tail _ hStep ih =>
    apply ih.trans
    cases hStep with
    | fourEnded i hTr x y z hxy hyz hOld hNew hy hz hx hy' =>
      exact original_measurable_ambient_changed_cuff_measure i l _ _ hTr
        x y z hxy hyz hOld hNew hy hz hx hy'
    | torus i hTr S T hS hT =>
      exact original_measurable_ambient_signed_once_crossing_cuff_measure i l _ _ hTr S T hS hT

/-- A physical pants path ending at the genuine image of each original
marking proves invariance under the actual inverse-precomposition action. -/
theorem actual_marked_WP_invariant_of_physical_pants_paths
    {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)
    (M : GeometricMarkingGroup P) (l : SL2Lift (Deck R.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hPaths : ∀ a : M.geometricAut,
      ∃ (r : PeripheralRelabelling P (Equiv.refl (Fin n))) (C : OriginalMarkedPantsChart P g L)
        (e : Equiv.Perm (Fin (pantsDimension g n))),
        r.deck = a.val ∧
        Relation.ReflTransGen OriginalMarkedPantsMeasureMove ⟨D, .ofClassical F⟩ C ∧
        ∀ j, (projection R.val ∘ r.lift) '' axisWall (C.1.axis j) = curveTrace (D.axis (e j))) :
    ∀ a : MappingClass P M, MeasurePreserving
      (BorderedWP.move P L (BorderedWP.actualBorderedInversePrecompositionAction P L M) a)
      (BorderedWP.markedFNMeasure F) (BorderedWP.markedFNMeasure F) := by
  let : M.inner.Normal := M.inner_normal
  intro a
  have hSurj : Function.Surjective (mappingClassOf P M) := QuotientGroup.mk'_surjective M.inner
  obtain ⟨b, rfl⟩ := hSurj a
  obtain ⟨r, C, e, hr, hPath, hTrace⟩ := hPaths b⁻¹
  have hMeasure := (actual_marked_pants_path_preserves_measure l hPath).symm
  simpa only [inv_inv] using
    actual_markedFNMeasure_invariant_of_measured_cuff_image l F C.2 hMeasure M b⁻¹ r hr e hTrace

end WP.V5.BoundaryRelabelProposal
