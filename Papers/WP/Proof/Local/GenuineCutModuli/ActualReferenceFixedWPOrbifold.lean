import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferenceFixedLengthPantsBound
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalFiniteWPOrbifold

/-! A uniformly bounded set of literal reference pants charts proves
finite positive WP volume and defines its normalized law at fixed lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal

/-- Genuine physical charts and the original geometric pants paths
give a finite positive WP orbifold measure on every fixed length face. -/
theorem exists_actual_finite_fixed_reference_WP
    {Q : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem Q.val n}
    (l : SL2Lift (Deck Q.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {D : ReferencePants Q P g} {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i)
    (F : BorderedWP.ClassicalFNCoordinates D L) (M : GeometricMarkingGroup P)
    (C₀ : ∀ E : ReferencePants Q P g, MeasurablePhysicalFNCoordinates E (fun _ => 0))
    (C : ∀ E : ReferencePants Q P g, MeasurablePhysicalFNCoordinates E L)
    (hPaths : ∀ E : ReferencePants Q P g,
      Relation.ReflTransGen (OriginalGeometricPantsMove l) D E) :
    ∃ ν : Measure (BorderedWP.Moduli P L),
      Nonempty (BorderedWP.OrbifoldMeasureCharts P F M
        (BorderedWP.actualBorderedInversePrecompositionAction P L M) ν) ∧
      0 < ν univ ∧ ν univ ≠ ⊤ ∧ IsProbabilityMeasure ((ν univ)⁻¹ • ν) := by
  obtain ⟨bound,hBound⟩ := exists_actual_reference_fixed_length_uniform_pants_cut D l L hL
  exact exists_actual_finite_fixed_bordered_WP l hL F M C₀ C hPaths bound hBound

end WP.V5.GenuineChildCut
