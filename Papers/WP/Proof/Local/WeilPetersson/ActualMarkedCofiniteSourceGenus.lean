import Papers.WP.Proof.Local.WeilPetersson.ActualCofiniteQuotientSource
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberPositiveCusp

/-! The model of the actual marked group has the genus of its original
reference decomposition, by transport of the actual singular Euler
characteristic. Its numerical genus is not chosen from the reference. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.WPSource

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicCusps WP.V5.Spectral.ActualCuspCountProof
open WP.Topology

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}

/-- The complete original source constructed from the marked representative
has the actual geometric genus determined by its original pants. -/
theorem actual_marked_cofiniteQuotientSource_genus
    (D : ReferencePants R P g) (ρ : FN.MarkedRepresentation P)
    (C : LabelledCuspGeometry (FN.markedImage ρ) n) :
    (actualCofiniteQuotientSource ⟨FN.markedImage ρ,ρ.property.cofinite⟩ C).genus = g := by
  let Γ : CofiniteSurfaceGroup := ⟨FN.markedImage ρ,ρ.property.cofinite⟩
  let l := classicalLift (Deck R.val) R.val.property.2
  let : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  have hRef := actual_reference_native_finite_area R l
  have hImg := actual_reference_native_finite_area Γ C.lift
  obtain ⟨G,_,hG⟩ := ρ.property.marking
  let E := l.equivalence.trans ((markedImageDeckEquiv ρ).trans C.lift.equivalence.symm)
  have hE (a : l.group) (z : ℍ) : G (a • z) = E a • G z := by
    change G ((a : SL(2, ℝ)) • z) = (E a : SL(2, ℝ)) • G z
    rw [← lift_action (Deck R.val) l a, hG, ← lift_action (Deck Γ.val) C.lift (E a)]
    have he : C.lift.equivalence (E a) = markedImageDeckEquiv ρ (l.equivalence a) :=
      C.lift.equivalence.apply_symm_apply _
    rw [he]
    rfl
  let H := originalSLOrbitHomeomorph l.group C.lift.group G E hE
  have hEuler : RationalActualCoreEuler.orbitEuler l.group hRef =
      RationalActualCoreEuler.orbitEuler C.lift.group hImg := by
    unfold RationalActualCoreEuler.orbitEuler
    rw [RationalHomology.finrank_eq_of_homotopyEquiv H.toHomotopyEquiv 0,
      RationalHomology.finrank_eq_of_homotopyEquiv H.toHomotopyEquiv 1,
      RationalHomology.finrank_eq_of_homotopyEquiv H.toHomotopyEquiv 2]
  have hGeo := actual_reference_geometricGenus R l hRef P D
  have hC₀ : cuspNumber l.group = n := actual_cuspClass_card R.val l P
  have hC₁ : cuspNumber C.lift.group = n := actual_cuspClass_card Γ.val C.lift C.peripheral
  rw [geometric_euler,geometric_euler,hGeo,hC₀,hC₁] at hEuler
  change geometricGenus C.lift.group hImg = g
  omega

end WP.V5.Local.WPSource
