import Papers.WP.Proof.Local.GenuineCutModuli.OriginalIdealTrinionPants
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalPantsLengthCover
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCofinitePhysicalWP
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrbifoldProbability
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualFixedFrickeOrbifoldMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedMarkedMixedPants
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFixedMarkedPantsFN
import Papers.WP.Proof.Local.WeilPetersson.ActualGeometricMarkingGroup

/-! Construct finite, positive WP measures on the actual representation
quotients from literal physical charts and paths of original geodesic pants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.BorderedSource
open WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedWP
open WP.V5.Local.CutTree (IsSimpleCut)

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g}

/-- Any full path of original elementary moves gives equality of the two
physical FN measures on the fixed original slice. -/
theorem actual_measured_pants_eq_of_geometric_path
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)
    (C : ∀ E : ReferencePants R P g, MeasurablePhysicalFNCoordinates E L)
    (E : ReferencePants R P g) (h : Relation.ReflTransGen (OriginalGeometricPantsMove l) D E) :
    (C E).measure = BorderedWP.markedFNMeasure F :=
  (actual_unordered_pants_path_preserves_marked_measure l
    (actual_reference_geometric_pants_paths_lift l (fun E => ⟨C E⟩) h
      (.ofClassical F) (C E))).symm

/-- The physical quotient and its normalized probability come from the real
trinion, exact geometric chart transitions, and a bounded original pants cut. -/
theorem exists_actual_finite_fixed_bordered_WP
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i) (F : BorderedWP.ClassicalFNCoordinates D L)
    (M : GeometricMarkingGroup P)
    (C₀ : ∀ E : ReferencePants R P g, MeasurablePhysicalFNCoordinates E (fun _ => 0))
    (C : ∀ E : ReferencePants R P g, MeasurablePhysicalFNCoordinates E L)
    (hPaths : ∀ E : ReferencePants R P g,
      Relation.ReflTransGen (OriginalGeometricPantsMove l) D E)
    (bound : ℝ) (hUniform : ∀ ρ : BorderedWP.MarkedRepresentation P L,
      ∃ a : Fin (pantsDimension g n) → PSLAxis R.val, IsSimpleCut R.val a ∧
        ∀ i, physicalLength (ρ.val.hom (a i).deck) ≤ bound) :
    ∃ ν : Measure (BorderedWP.Moduli P L),
      Nonempty (BorderedWP.OrbifoldMeasureCharts P F M
        (actualBorderedInversePrecompositionAction P L M) ν) ∧
      0 < ν univ ∧ ν univ ≠ ⊤ ∧ IsProbabilityMeasure ((ν univ)⁻¹ • ν) := by
  obtain ⟨R₃,P₃,⟨trinion⟩⟩ := exists_actual_ideal_trinion_reference_pants
  have hInv := actual_marked_WP_invariant_of_reference_geometric_pants_paths l F M
    (fun E => ⟨C E⟩) (fun _ E _ => hPaths E)
  obtain ⟨ν,⟨O⟩⟩ := exists_actual_fixed_bordered_orbifoldMeasure F M hL hInv
  have hFinite := actual_bordered_mass_finite_of_uniform_reference_pants_bound l trinion F
    (actualBorderedInversePrecompositionAction P L M) O (actualZeroSliceIdentification P)
    (actualBorderedInversePrecompositionAction P (fun _ => 0) M) C₀ C
    (fun E => actual_measured_pants_eq_of_geometric_path l F C E (hPaths E)) bound hUniform
  refine ⟨ν,⟨O⟩,?_,hFinite,orbifoldMeasureCharts_normalized_probability O hFinite⟩
  exact (orbifoldMeasureCharts_image_pos O 0).trans_le (measure_mono (subset_univ _))

/-- With actual zero-slice coordinates and geometric pants paths, the
complete-cusped quotient has a finite positive original WP atlas and probability. -/
theorem exists_actual_finite_cofinite_WP
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (F : BorderedWP.ClassicalFNCoordinates D (fun _ => 0)) (M : GeometricMarkingGroup P)
    (C : ∀ E : ReferencePants R P g, MeasurablePhysicalFNCoordinates E (fun _ => 0))
    (hPaths : ∀ E : ReferencePants R P g,
      Relation.ReflTransGen (OriginalGeometricPantsMove l) D E) :
    ∃ μ : Measure (FN.UnmarkedClass P),
      Nonempty (WPSource.OrbifoldMeasureCharts P (cofiniteCoordinatesOfActualZeroSlice F) M
        (WPSource.actualInversePrecompositionAction P M) (MeasurableEquiv.refl _) μ) ∧
      0 < μ univ ∧ μ univ ≠ ⊤ ∧ IsProbabilityMeasure ((μ univ)⁻¹ • μ) := by
  obtain ⟨ν,⟨O⟩,hPos,hFinite,_⟩ := exists_actual_finite_fixed_bordered_WP
    l (fun _ => le_rfl) F M C C hPaths _
    (actual_reference_zero_marked_uniform_pants_cut D D.stable l)
  let e := (actualZeroSliceIdentification P).moduli.toMeasurableEquiv
  let μ := ν.map e
  have hMass : μ univ = ν univ := by
    rw [Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ]
  have hBack : μ.map e.symm = ν := e.symm.map_map_symm
  have hAtlas : Nonempty (WPSource.OrbifoldMeasureCharts P (cofiniteCoordinatesOfActualZeroSlice F) M
      (WPSource.actualInversePrecompositionAction P M) (MeasurableEquiv.refl _) μ) := by
    apply actual_cofinite_orbifold_charts_of_zero_slice F M (MeasurableEquiv.refl _) μ
    change BorderedWP.OrbifoldMeasureCharts P F M
      (actualBorderedInversePrecompositionAction P (fun _ => 0) M) (μ.map e.symm)
    rw [hBack]
    exact O
  refine ⟨μ,hAtlas,hMass.symm ▸ hPos,hMass.symm ▸ hFinite,?_⟩
  apply isProbabilityMeasure_iff.mpr
  simp only [Measure.smul_apply, smul_eq_mul, hMass, ENNReal.inv_mul_cancel hPos.ne' hFinite]

/-- At every prescribed nonnegative trinion boundary vector the literal
reference admits a genuine FN chart, finite positive WP mass and its probability. -/
theorem exists_actual_ideal_reference_trinion_WP (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i) :
    ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (D : ReferencePants R P 0)
      (F : BorderedWP.ClassicalFNCoordinates D L) (ν : Measure (BorderedWP.Moduli P L)),
      Nonempty (BorderedWP.OrbifoldMeasureCharts P F (actualGeometricMarkingGroup P)
        (actualBorderedInversePrecompositionAction P L (actualGeometricMarkingGroup P)) ν) ∧
      0 < ν univ ∧ ν univ ≠ ⊤ ∧ IsProbabilityMeasure ((ν univ)⁻¹ • ν) := by
  obtain ⟨R,P,⟨D⟩⟩ := exists_actual_ideal_trinion_reference_pants
  obtain ⟨ρ⟩ := exists_actual_prescribed_marked_mixed_pants R P D L hL
  let F := actualFixedMarkedPantsCoordinates D ρ
  let M := actualGeometricMarkingGroup P
  obtain ⟨ν,hFinite,⟨O⟩⟩ := exists_actual_fixed_marked_pants_orbifold D M F hL
  refine ⟨R,P,D,F,ν,⟨O⟩,?_,hFinite,orbifoldMeasureCharts_normalized_probability O hFinite⟩
  exact (orbifoldMeasureCharts_image_pos O 0).trans_le (measure_mono (subset_univ _))

end WP.V5.GenuineChildCut
