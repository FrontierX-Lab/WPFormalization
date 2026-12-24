import Papers.WP.Proof.Local.GenuineCutModuli.OriginalFiniteWPOrbifold
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualZeroFrickeRootedPrimitiveLengthLaw

/-! Primitive length and rooted laws on the original finite WP quotient,
using the same measured chart atlas for normalization and sampling. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedWP
open WP.V5.Local.SurfaceRooting

/-- Every physical labelled trinion length vector has its actual primitive
geodesic length law under the normalized original WP measure. -/
theorem exists_actual_ideal_reference_trinion_primitive_WP_law
    (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i) :
    ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (D : ReferencePants R P 0)
      (F : BorderedWP.ClassicalFNCoordinates D L) (ν : Measure (BorderedWP.Moduli P L)),
      Nonempty (BorderedWP.OrbifoldMeasureCharts P F (actualGeometricMarkingGroup P)
        (actualBorderedInversePrecompositionAction P L (actualGeometricMarkingGroup P)) ν) ∧
      0 < ν univ ∧ ν univ ≠ ⊤ ∧
      IsProbabilityMeasure (((ν univ)⁻¹ • ν).map (actualPrimitiveLengthMeasure P L)) := by
  obtain ⟨R,P,D,F,ν,⟨O⟩,hPos,hFin,_⟩ := exists_actual_ideal_reference_trinion_WP L hL
  exact ⟨R,P,D,F,ν,⟨O⟩,hPos,hFin,actual_primitive_length_process_probability P L O hFin⟩

/-- The literal three-cusp trinion has a joint actual primitive and rooted
probability, with both marginals governed by the same original WP measure. -/
theorem exists_actual_ideal_reference_trinion_rooted_WP_law :
    ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (D : ReferencePants R P 0)
      (F : BorderedWP.ClassicalFNCoordinates D (fun _ => 0))
      (ν : Measure (BorderedWP.Moduli P (fun _ => 0))),
      Nonempty (BorderedWP.OrbifoldMeasureCharts P F (actualGeometricMarkingGroup P)
        (actualBorderedInversePrecompositionAction P (fun _ => 0)
          (actualGeometricMarkingGroup P)) ν) ∧
      0 < ν univ ∧ ν univ ≠ ⊤ ∧
      let μ := (ν univ)⁻¹ • ν
      let law := actualZeroFrickeRootedPrimitiveLengthLaw P ν
      IsProbabilityMeasure law ∧
        law.fst = μ.map (actualPrimitiveLengthMeasure P (fun _ => 0)) ∧
        law.snd = μ.bind (zeroFrickeRootLaw P (actualZeroSliceIdentification P)) := by
  obtain ⟨R,P,D,F,ν,⟨O⟩,hPos,hFin,_⟩ :=
    exists_actual_ideal_reference_trinion_WP (fun _ => 0) (fun _ => le_rfl)
  exact ⟨R,P,D,F,ν,⟨O⟩,hPos,hFin,actual_zeroFrickeRootedPrimitiveLengthLaw_probability P O hFin⟩

end WP.V5.GenuineChildCut
