import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalMarkedFrickeGlobalSection
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.ActualStandardBorel
import Papers.WP.Proof.Local.ActualCutFibres.QuotientRegularity
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.PeripheralBorel
import Papers.WP.Proof.Local.BorderedSource.MarkedReferenceStraightening
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTotalBorderedMarkingAction

/-! The original total marked face is standard Borel before choosing any
joint Fenchel–Nielsen chart. Its actual length parameters are continuous. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.WPSource WP.V5.Local.BasedCarrier WP.V5.Local.CoreMarking WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel.Axial.Classification

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))

/-- The literal globally normalized representatives identify the original
marked quotient with a Borel subset of the original raw physical face. -/
theorem actual_totalMarkedFricke_standardBorelSpace : StandardBorelSpace (TotalMarkedClass P Z) := by
  let : MeasurableSpace (TotalRepresentation P Z) := borel (TotalRepresentation P Z)
  let : BorelSpace (TotalRepresentation P Z) := ⟨rfl⟩
  let : StandardBorelSpace (TotalRepresentation P Z) := actual_totalRepresentation_standardBorel R P Z
  let : PolishSpace (Representation R) := representation_polishSpace R
  let inc : TotalRepresentation P Z → LengthFace n Z × Representation R := Subtype.val
  let : T2Space (TotalRepresentation P Z) := (show IsEmbedding inc from
    Topology.IsEmbedding.subtypeVal).t2Space
  obtain ⟨s,hs,hSection⟩ := exists_continuous_actual_totalMarkedFricke_section P Z
  let q := totalMarkedProjection P Z
  have hQ : Continuous q := continuous_quot_mk
  have hRange : range s = {ρ | s (q ρ) = ρ} := by
    ext ρ
    constructor
    · rintro ⟨y,rfl⟩
      change s (totalMarkedProjection P Z (s y)) = s y
      rw [hSection y]
    · intro h
      exact ⟨q ρ,h⟩
  have hClosed : IsClosed (range s) := hRange ▸ isClosed_eq (hs.comp hQ) continuous_id
  let : StandardBorelSpace (range s) := hClosed.measurableSet.standardBorel
  let e : TotalMarkedClass P Z ≃ range s :=
    { toFun := fun y => ⟨s y,mem_range_self y⟩
      invFun := fun ρ => q ρ.val
      left_inv := hSection
      right_inv := by rintro ⟨_,y,rfl⟩; exact Subtype.ext (congrArg s (hSection y)) }
  have he : TotalMarkedClass P Z ≃ᵐ range s :=
    { toEquiv := e
      measurable_toFun := by
        change Measurable (fun y => (⟨s y,mem_range_self y⟩ : range s))
        exact hs.measurable.subtype_mk
      measurable_invFun := by
        change Measurable (fun ρ : range s => q ρ.val)
        exact hQ.measurable.comp measurable_subtype_coe }
  exact WP.V5.ActualCutFibres.standardBorel_of_measurableEquiv he

/-- External lengths are continuous on the original total marked face. -/
theorem continuous_actualTotalMarkedLength : Continuous (totalMarkedLength P Z) := by
  have h : IsQuotientMap (totalMarkedProjection P Z) := isQuotientMap_quot_mk
  exact h.continuous_iff.mpr (continuous_fst.comp continuous_subtype_val)

/-- The physical minimum displacement associated with an original marked word. -/
def actual_totalMarkedWordLength (a : Deck R.val) : TotalMarkedClass P Z → ℝ :=
  Quot.lift (fun ρ : TotalRepresentation P Z => physicalLength (ρ.val.2.hom a)) (by
    intro ρ τ h
    obtain ⟨_,c,hc⟩ := h
    rw [hc]
    simpa only [inv_inv] using (physicalLength_conjugate (ρ.val.2.hom a) c⁻¹).symm)

/-- The physical length attached to a single original primitive waist. -/
def actual_totalMarkedPhysicalLength (a : PSLAxis R.val) : TotalMarkedClass P Z → ℝ :=
  actual_totalMarkedWordLength P Z a.deck

private theorem axial_physical_length_eq_arcosh {g : PSL2} (hg : IsAxial g) :
    physicalLength g = 2 * Real.arcosh (originalAbsoluteTrace g / 2) ∧
    2 < originalAbsoluteTrace g := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective g
  have hAx := (isAxial_mk_iff A).mp hg
  rw [originalAbsoluteTrace_project]
  exact ⟨translationLength_eq_arcosh _ hAx,hAx⟩

/-- A single original word that is axial on the physical face has
continuous minimum displacement on its actual marked quotient. -/
theorem continuous_actual_totalMarkedWordLength (a : Deck R.val)
    (hAx : ∀ ρ : TotalRepresentation P Z, IsAxial (ρ.val.2.hom a)) :
    Continuous (actual_totalMarkedWordLength P Z a) := by
  have h : IsQuotientMap (totalMarkedProjection P Z) := isQuotientMap_quot_mk
  apply h.continuous_iff.mpr
  let F (ρ : TotalRepresentation P Z) := ρ.val.2.hom a
  have hF : Continuous F := (continuous_representation_evaluation R a).comp
    (continuous_snd.comp continuous_subtype_val)
  have he : (fun ρ => actual_totalMarkedWordLength P Z a (totalMarkedProjection P Z ρ)) =
      fun ρ => 2 * Real.arcosh (originalAbsoluteTrace (F ρ) / 2) :=
    funext fun ρ => (axial_physical_length_eq_arcosh (hAx ρ)).1
  change Continuous (fun ρ => actual_totalMarkedWordLength P Z a (totalMarkedProjection P Z ρ))
  rw [he]
  exact continuous_const.mul (Real.continuousOn_arcosh.comp_continuous
    ((continuous_originalAbsoluteTrace.comp hF).div_const 2)
    (fun ρ => show 1 ≤ originalAbsoluteTrace (F ρ) / 2 from by
      linarith [(axial_physical_length_eq_arcosh (hAx ρ)).2]))

/-- Interior cuff lengths are the same continuous physical lengths jointly
in the external and internal parameters of the original face. -/
theorem continuous_actual_totalMarkedPhysicalLength (l : SL2Lift (Deck R.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (a : PSLAxis R.val) :
    Continuous (actual_totalMarkedPhysicalLength P Z a) := by
  exact continuous_actual_totalMarkedWordLength P Z a.deck fun ρ =>
    marked_reference_axis_is_axial (⟨ρ.val.2,ρ.property⟩ : MarkedRepresentation P ρ.val.1.val) l a

/-- The same axial test word can be read continuously across the full face
once it is known to be axial at one actual representation. -/
theorem continuous_actual_totalMarkedWordLength_of_one_axial (a : Deck R.val)
    (ρ₀ : TotalRepresentation P Z) (hAx : IsAxial (ρ₀.val.2.hom a)) :
    Continuous (actual_totalMarkedWordLength P Z a) :=
  continuous_actual_totalMarkedWordLength P Z a
    (fun ρ => actual_total_axial_word_of_same_face P Z ρ₀ ρ a hAx)

end WP.V5.Local.BorderedSource
