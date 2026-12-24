import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualSelectedCofiniteCurves
import Papers.WP.Proof.Local.WeilPetersson.ActualPositiveReferencePeripherals

/-! Each marked cusp can be oriented into its actual positive period-one
frame while retaining the exact original labelled cusp class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.WordMinimum WP.V5.Local.MarkedReference
open WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}

/-- The literal represented group of any complete marked point admits
its own genuine period-one cusp atlas with unchanged cusp label classes. -/
theorem exists_actual_signed_marked_cusp_atlas (ρ : FN.MarkedRepresentation P) :
    ∃ C : LabelledCuspGeometry (FN.markedImage ρ) n, ∀ j,
      C.peripheral.generator j = (markedImagePeripheral ρ).generator j ∨
        C.peripheral.generator j = ((markedImagePeripheral ρ).generator j)⁻¹ := by
  let Γ := cofiniteMarkedImage ρ
  let l := surfaceLift Γ.val
  let : DiscreteTopology l.group := lift_discrete (Deck Γ.val) l
  let : IsCancelSMul (Deck Γ.val) ℍ :=
    native_free_of_torsionFree (Deck Γ.val) Γ.val.property.2
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ.val) l
  obtain ⟨Q,hQ⟩ := exists_actual_positive_peripheral_system (R := Γ) (markedImagePeripheral ρ)
  have hFrame (j : Fin n) :
      ∃ A : SL(2, ℝ), inFrame A (peripheralLift Γ.val l Q j) = unipotent 1 ∨
        inFrame A (peripheralLift Γ.val l Q j) = -unipotent 1 := by
    apply positiveParabolicPSL_unit_frame
    change PositiveParabolicPSL (QuotientGroup.mk (peripheralLift Γ.val l Q j).val : PSL2)
    rw [l.projects,peripheralLift_project]
    exact (hQ j).2
  choose A hA using hFrame
  exact ⟨labelledCuspGeometryOfPositiveFrames Γ Q l (actual_reference_native_finite_area Γ l) A hA,
    fun j => (hQ j).1⟩

/-- Changing the representative orientation at an original cusp preserves
the indexing equivalence to the actual unoriented cusp classes. -/
theorem actual_peripheral_cusp_equiv_eq_of_signed_generators (Γ : SurfaceGroup)
    (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (P Q : PeripheralSystem Γ n)
    (h : ∀ j, Q.generator j = P.generator j ∨ Q.generator j = (P.generator j)⁻¹) :
    peripheralCuspClassEquiv Γ l P = peripheralCuspClassEquiv Γ l Q := by
  ext j
  apply (parabolicCuspClass_eq_iff l.group
    (peripheralPrimitive Γ l P j) (peripheralPrimitive Γ l Q j)).mpr
  refine ⟨1,?_⟩
  change peripheralLift Γ l Q j = 1*peripheralLift Γ l P j*1⁻¹ ∨
    peripheralLift Γ l Q j = 1*(peripheralLift Γ l P j)⁻¹*1⁻¹
  simp only [one_mul,inv_one,mul_one]
  rcases h j with hj | hj
  · exact Or.inl (congrArg l.equivalence.symm hj)
  · exact Or.inr (by simpa only [peripheralLift,map_inv] using congrArg l.equivalence.symm hj)

set_option maxHeartbeats 800000 in
-- The original literal cut depends on both the coherent lift and the actual cusp labels.
/-- The same singleton physical planar labels are read from the cusp atlas
even when a particular cusp's positive frame uses the inverse generator. -/
theorem actual_cofinite_curve_planarSide_signed_literal
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {g : ℕ} (D : ReferencePants R P g)
    (ρ : FN.MarkedRepresentation P) (C : LabelledCuspGeometry (FN.markedImage ρ) n)
    (hC : ∀ j, C.peripheral.generator j = (markedImagePeripheral ρ).generator j ∨
      C.peripheral.generator j = ((markedImagePeripheral ρ).generator j)⁻¹)
    (c : (actualCofiniteQuotientSource (cofiniteMarkedImage ρ) C).curves.Primitive)
    (S : Finset (Fin n)) :
    let : IsCancelSMul C.lift.group ℍ := C.free
    let : DiscreteTopology C.lift.group := C.discrete
    actualCofiniteCurvePlanarSide (g := g) l ρ C c = some S ↔ 0 < g ∧
      ∃ (b : PSLAxis (FN.markedImage ρ))
        (hb : IsSimpleCut (FN.markedImage ρ) (fun _ : Fin 1 => b)),
        Classes.classOf C.lift.group
          (nativePrimitiveAxis (FN.markedImage ρ) C.lift b) = c ∧
          (originalSingletonCutData (R := cofiniteMarkedImage ρ)
            C.peripheral C.lift b hb).PlanarSide 0 S := by
  dsimp only
  let : IsCancelSMul C.lift.group ℍ := C.free
  let : DiscreteTopology C.lift.group := C.discrete
  let e := actualMarkedPrimitiveEquiv l ρ C.lift
  obtain ⟨a,rfl⟩ := e.surjective c
  have h := actual_marked_native_planar_side_spec l ρ C.lift D a S
  have hBase : actualCofiniteCurvePlanarSide (g := g) l ρ C (e a) =
      originalReferencePlanarSide P l g
        (referenceWordClass (nativeReferencePSLAxis R.val l a).deck) := by
    change originalReferencePlanarSide P l g
      (referenceWordClass (nativeReferencePSLAxis R.val l (e.symm (e a))).deck) = _
    rw [e.symm_apply_apply]
  have hCut (b : PSLAxis (FN.markedImage ρ))
      (hb : IsSimpleCut (FN.markedImage ρ) (fun _ : Fin 1 => b)) :
      originalSingletonCutData (R := cofiniteMarkedImage ρ) C.peripheral C.lift b hb =
        originalSingletonCutData (R := cofiniteMarkedImage ρ)
          (markedImagePeripheral ρ) C.lift b hb := by
    unfold originalSingletonCutData
    rw [actual_peripheral_cusp_equiv_eq_of_signed_generators
      (FN.markedImage ρ) C.lift (markedImagePeripheral ρ) C.peripheral hC]
  rw [hBase]
  exact h.trans (and_congr_right fun _ => by simp only [e,hCut,actualMarkedNativePlanarLabels])

end WP.V5.GenuineChildCut
