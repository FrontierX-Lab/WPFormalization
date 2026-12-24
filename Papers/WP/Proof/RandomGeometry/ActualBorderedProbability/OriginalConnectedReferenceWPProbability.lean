import Papers.WP.Proof.Local.GenuineCutModuli.OriginalConnectedReferenceWPOrbifold
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceZeroPantsBound
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualZeroFrickeRootedPrimitiveLengthLaw

/-! The finite original WP quotient and the primitive and rooted laws
use exactly the same physical measure for every connected reference type. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.SurfaceRooting
open WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedWP
open WP.V5.Local.CutTree (IsSimpleCut)

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "M" => actualGeometricMarkingGroup P

include l in
/-- For the supplied physical chart family the actual finite bordered WP
quotient gives a probability on its original primitive length process. -/
theorem exists_actual_connected_reference_primitive_WP_law
    {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i) (F : BorderedWP.ClassicalFNCoordinates D L)
    (C₀ : ∀ E : ReferencePants R P g, MeasurablePhysicalFNCoordinates E (fun _ => 0))
    (C : ∀ E : ReferencePants R P g, MeasurablePhysicalFNCoordinates E L)
    (bound : ℝ) (hUniform : ∀ ρ : BorderedWP.MarkedRepresentation P L,
      ∃ a : Fin (pantsDimension g n) → PSLAxis R.val, IsSimpleCut R.val a ∧
        ∀ i, physicalLength (ρ.val.hom (a i).deck) ≤ bound) :
    ∃ ν : Measure (BorderedWP.Moduli P L),
      Nonempty (BorderedWP.OrbifoldMeasureCharts P F M
        (actualBorderedInversePrecompositionAction P L M) ν) ∧
      0 < ν univ ∧ ν univ ≠ ⊤ ∧
      IsProbabilityMeasure (((ν univ)⁻¹ • ν).map (actualPrimitiveLengthMeasure P L)) := by
  obtain ⟨ν,⟨O⟩,hPos,hFinite,_⟩ :=
    exists_actual_connected_reference_finite_bordered_WP l hL F C₀ C bound hUniform
  exact ⟨ν,⟨O⟩,hPos,hFinite,actual_primitive_length_process_probability P L O hFinite⟩

include l in
/-- The original complete-cusped reference has a joint primitive and
rooted probability with the two actual marginals of the same WP measure. -/
theorem exists_actual_connected_reference_rooted_WP_law
    (F : BorderedWP.ClassicalFNCoordinates D (fun _ => 0))
    (C : ∀ E : ReferencePants R P g, MeasurablePhysicalFNCoordinates E (fun _ => 0)) :
    ∃ ν : Measure (BorderedWP.Moduli P (fun _ => 0)),
      Nonempty (BorderedWP.OrbifoldMeasureCharts P F M
        (actualBorderedInversePrecompositionAction P (fun _ => 0) M) ν) ∧
      0 < ν univ ∧ ν univ ≠ ⊤ ∧
      let μ := (ν univ)⁻¹ • ν
      let law := actualZeroFrickeRootedPrimitiveLengthLaw P ν
      IsProbabilityMeasure law ∧
        law.fst = μ.map (actualPrimitiveLengthMeasure P (fun _ => 0)) ∧
        law.snd = μ.bind (zeroFrickeRootLaw P (actualZeroSliceIdentification P)) := by
  obtain ⟨ν,⟨O⟩,hPos,hFinite,_⟩ :=
    exists_actual_connected_reference_finite_bordered_WP l (fun _ => le_rfl) F C C _
      (actual_reference_zero_marked_uniform_pants_cut D D.stable l)
  refine ⟨ν,⟨O⟩,hPos,hFinite,?_⟩
  exact actual_zeroFrickeRootedPrimitiveLengthLaw_probability P O hFinite

end WP.V5.GenuineChildCut
