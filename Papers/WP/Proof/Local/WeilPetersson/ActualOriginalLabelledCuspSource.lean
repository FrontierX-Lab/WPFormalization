import Papers.WP.Proof.Local.WeilPetersson.ActualMarkedCuspGeometry
import Papers.WP.Proof.Local.WeilPetersson.ActualParabolicOrientation
import Papers.WP.Proof.Local.WeilPetersson.FNCoordinates
import Papers.WP.Proof.Geometry.CoherentSL.Lift
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area

/-! The actual marked FN space has a single positive orientation at each
positively marked cusp, and the original unmarked classes have literal
same-source labelled cusp atlases on their represented quotient groups. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.WPSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Spectral.ActualCuspCountProof

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}

private def positivelyMarkedWord (b : Deck R.val) : MarkedClass P → Prop :=
  Quot.lift (fun ρ : FN.MarkedRepresentation P => PositiveParabolicPSL (ρ.val.hom b))
    (fun _ _ ⟨d,hd⟩ => propext (positiveParabolicPSL_iff_of_conj
      (isConj_iff.mpr ⟨d⁻¹,by simpa only [inv_inv] using (hd b).symm⟩)))

private theorem positivelyMarkedWord_isClopen (b : Deck R.val)
    (hPar : IsParabolicPSL (b : PSL2)) :
    IsClopen {x : MarkedClass P | positivelyMarkedWord b x} := by
  let π : FN.MarkedRepresentation P → MarkedClass P := toMarkedClass
  have hπ : IsQuotientMap π := isQuotientMap_quot_mk
  have hA : Continuous (fun ρ : FN.MarkedRepresentation P => ρ.val.hom b) :=
    (continuous_representation_evaluation R b).comp continuous_subtype_val
  have hType (ρ : FN.MarkedRepresentation P) : IsParabolicPSL (ρ.val.hom b) :=
    (ρ.property.typePreserving b).mpr hPar
  have hNear (ρ : FN.MarkedRepresentation P) :
      ∀ᶠ σ in 𝓝 ρ, PositiveParabolicPSL (ρ.val.hom b) ↔
        PositiveParabolicPSL (σ.val.hom b) :=
    (eventually_isConj_actual_parabolic hA.continuousAt hType).mono fun _ h =>
      positiveParabolicPSL_iff_of_conj h
  refine ⟨hπ.isClosed_preimage.mp ?_, hπ.isOpen_preimage.mp ?_⟩
  · rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro ρ hρ
    exact (hNear ρ).mono fun _ hσ => fun hp => hρ (hσ.mpr hp)
  · apply isOpen_iff_mem_nhds.mpr
    intro ρ hρ
    exact (hNear ρ).mono fun _ hσ => hσ.mp hρ

private theorem positiveFNDomain_preconnected :
    PreconnectedSpace (PositiveFNDomain g n) := by
  have hEq : fnPositiveCone g n =
      (Set.univ.pi (fun _ : Fin (pantsDimension g n) => Ioi (0 : ℝ))) ×ˢ Set.univ := by
    ext x
    simp [fnPositiveCone]
  apply isPreconnected_iff_preconnectedSpace.mp
  rw [hEq]
  have hTwist : Convex ℝ (univ : Set (Fin (pantsDimension g n) → ℝ)) := convex_univ
  exact ((convex_pi (fun _ _ => convex_Ioi (0 : ℝ))).prod hTwist).isPreconnected

/-- A word marked by a positively oriented parabolic at one actual marked
surface has that same orientation at every point of the physical FN chart. -/
theorem actual_positive_peripheral_orientation_on_marked_FN
    {D : ReferencePants R P g} (F : ClassicalFNCoordinates D)
    (ρ₀ : FN.MarkedRepresentation P) (i : Fin n)
    (h₀ : PositiveParabolicPSL (ρ₀.val.hom (P.generator i)))
    (ρ : FN.MarkedRepresentation P) : PositiveParabolicPSL (ρ.val.hom (P.generator i)) := by
  let : PreconnectedSpace (PositiveFNDomain g n) := positiveFNDomain_preconnected
  let : PreconnectedSpace (MarkedClass P) :=
    F.chart.symm.surjective.denseRange.preconnectedSpace F.chart.symm.continuous
  have hU := (positivelyMarkedWord_isClopen (P := P) (P.generator i) (P.parabolic i)).eq_univ
    ⟨toMarkedClass ρ₀, h₀⟩
  change toMarkedClass ρ ∈ {x : MarkedClass P | positivelyMarkedWord (P.generator i) x}
  rw [hU]
  exact mem_univ _

private def actualMarkedLabelledCuspGeometry (ρ : FN.MarkedRepresentation P)
    (h : ∀ i, PositiveParabolicPSL (ρ.val.hom (P.generator i))) :
    LabelledCuspGeometry (FN.markedImage ρ) n := by
  let Γ : CofiniteSurfaceGroup := ⟨FN.markedImage ρ, ρ.property.cofinite⟩
  let Q := markedImagePeripheral ρ
  let l := classicalLift (Deck Γ.val) Γ.val.property.2
  let : DiscreteTopology l.group := classicalLift_discrete (Deck Γ.val) Γ.val.property.2
  let : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ.val) Γ.val.property.2
  have hFin : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤ := by
    have hArea := (liftForward_measurePreserving Γ.val l).measure_preimage
      MeasurableSet.univ.nullMeasurableSet
    rw [preimage_univ] at hArea
    exact hArea.trans_ne Γ.property.2
  have hFrame (i : Fin n) :
      ∃ F : SL(2, ℝ), inFrame F (peripheralLift Γ.val l Q i) = unipotent 1 ∨
        inFrame F (peripheralLift Γ.val l Q i) = -unipotent 1 := by
    have hProj : (QuotientGroup.mk (peripheralLift Γ.val l Q i).val : PSL2) =
        ρ.val.hom (P.generator i) := by
      rw [l.projects, peripheralLift_project]
      rfl
    apply positiveParabolicPSL_unit_frame
    change PositiveParabolicPSL (QuotientGroup.mk (peripheralLift Γ.val l Q i).val)
    rw [hProj]
    exact h i
  choose E hE using hFrame
  exact labelledCuspGeometryOfPositiveFrames Γ Q l hFin E hE

/-- The complete cusp atlas on an original marked FN representative,
using its literal transported peripheral words at their existing indices. -/
def labelledCuspGeometryOfMarkedFN
    {D : ReferencePants R P g} (F : ClassicalFNCoordinates D)
    (ρ₀ : FN.MarkedRepresentation P)
    (h₀ : ∀ i, PositiveParabolicPSL (ρ₀.val.hom (P.generator i)))
    (ρ : FN.MarkedRepresentation P) : LabelledCuspGeometry (FN.markedImage ρ) n :=
  actualMarkedLabelledCuspGeometry ρ (fun i =>
    actual_positive_peripheral_orientation_on_marked_FN F ρ₀ i (h₀ i) ρ)

/-- No conjugacy correction to the original marked peripheral is needed
on this selected atlas. -/
@[simp] theorem labelledCuspGeometryOfMarkedFN_peripheral
    {D : ReferencePants R P g} (F : ClassicalFNCoordinates D)
    (ρ₀ : FN.MarkedRepresentation P)
    (h₀ : ∀ i, PositiveParabolicPSL (ρ₀.val.hom (P.generator i)))
    (ρ : FN.MarkedRepresentation P) :
    (labelledCuspGeometryOfMarkedFN F ρ₀ h₀ ρ).peripheral = markedImagePeripheral ρ := rfl

/-- Every actual unmarked quotient representative has its original complete
labelled cusp atlas, and it represents any original marking of the same point
with the same ordered positive labels. -/
theorem exists_actual_labelled_cusp_source_of_FN_coordinates
    {D : ReferencePants R P g} (F : ClassicalFNCoordinates D)
    (ρ₀ : FN.MarkedRepresentation P)
    (h₀ : ∀ i, PositiveParabolicPSL (ρ₀.val.hom (P.generator i)))
    (s : UnmarkedClass P → FN.MarkedRepresentation P)
    (hs : RightInverse s toUnmarkedClass) :
    ∃ C : ∀ x, LabelledCuspGeometry (FN.markedImage (s x)) n,
      ∀ ρ : FN.MarkedRepresentation P,
        IsSameLabelledSource P ρ (FN.markedImage (s (toUnmarkedClass ρ)))
          (C (toUnmarkedClass ρ)).peripheral := by
  refine ⟨fun x => labelledCuspGeometryOfMarkedFN F ρ₀ h₀ (s x), ?_⟩
  intro ρ
  have hEq : toUnmarkedClass ρ = toUnmarkedClass (s (toUnmarkedClass ρ)) := (hs _).symm
  have hOrbit := (actualOrbitDictionary P _ _).mpr
    ((toUnmarkedClass_eq_iff_labelledImageEquivalent P _ _).mp hEq)
  exact sameLabelledSource_markedImage_of_markingOrbit hOrbit

end WP.V5.Local.WPSource
