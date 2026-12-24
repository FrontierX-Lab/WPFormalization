import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferenceJointWPFromOriginalSections
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceAuxiliaryFamily
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceMixedLengthSections
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCofinitePhysicalWP
import Mathlib.Probability.Kernel.Basic

/-! Actual fixed and varying-length original WP measures, with the
normalized probability kernel supported on its own physical length slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Stage1.CoherentLift
open WP.V5.BoundaryRelabelProposal
open WP.V5.Local.BorderedWP (actualZeroSliceIdentification cofiniteCoordinatesOfActualZeroSlice
  actual_cofinite_orbifold_charts_of_zero_slice)

/-- The same fixed marked charts supply the finite positive original WP
measure and its genuine normalized joint probability on every face. -/
theorem exists_actual_reference_joint_WP_laws
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    (D : ReferencePants R P g) (Z : Set (Fin n)) :
    let M := actualGeometricMarkingGroup P
    ∃ (F : ∀ L : LengthFace n Z, BorderedWP.ClassicalFNCoordinates D L.val)
      (ν : ∀ L : LengthFace n Z, Measure (BorderedWP.Moduli P L.val)),
      (∀ L, Nonempty (BorderedWP.OrbifoldMeasureCharts P (F L) M
        (BorderedWP.actualBorderedInversePrecompositionAction P L.val M) (ν L)) ∧
          0 < ν L univ ∧ ν L univ ≠ ⊤ ∧ IsProbabilityMeasure ((ν L univ)⁻¹ • ν L)) ∧
      Measurable (fun L => (ν L).map (moduliSlice P L)) ∧
      Measurable (fun L => (((ν L) univ)⁻¹ • ν L).map (moduliSlice P L)) ∧
      ∀ L, IsProbabilityMeasure ((((ν L) univ)⁻¹ • ν L).map (moduliSlice P L)) := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  exact exists_actual_reference_joint_WP_laws_of_length_sections l D Z
    (fun _ hL E ell => actual_reference_mixed_length_sections E hL ell)

/-- The actual cofinite marked WP charts carry precisely the original
all-zero fixed-slice measure and its normalized probability. -/
theorem exists_actual_reference_cofinite_WP_law
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    (D : ReferencePants R P g) :
    let M := actualGeometricMarkingGroup P
    ∃ (F : FN.ClassicalFNCoordinates D) (μ : Measure (FN.UnmarkedClass P)),
      Nonempty (WPSource.OrbifoldMeasureCharts P F M
        (WPSource.actualInversePrecompositionAction P M) (MeasurableEquiv.refl _) μ) ∧
      0 < μ univ ∧ μ univ ≠ ⊤ ∧ IsProbabilityMeasure ((μ univ)⁻¹ • μ) := by
  let L := zeroFace n
  let M := actualGeometricMarkingGroup P
  obtain ⟨F,ν,hCharts,_,_,_⟩ := exists_actual_reference_joint_WP_laws D univ
  obtain ⟨⟨O⟩,hPos,hFinite,_⟩ := hCharts L
  let e := (actualZeroSliceIdentification P).moduli.toMeasurableEquiv
  let μ := (ν L).map e
  have hMass : μ univ = (ν L) univ := by
    rw [Measure.map_apply e.measurable MeasurableSet.univ,preimage_univ]
    rfl
  have hBack : μ.map e.symm = ν L := e.symm.map_map_symm
  have hAtlas : Nonempty (WPSource.OrbifoldMeasureCharts P
      (cofiniteCoordinatesOfActualZeroSlice (F L)) M
      (WPSource.actualInversePrecompositionAction P M) (MeasurableEquiv.refl _) μ) := by
    apply actual_cofinite_orbifold_charts_of_zero_slice (F L) M (MeasurableEquiv.refl _) μ
    change BorderedWP.OrbifoldMeasureCharts P (F L) M
      (BorderedWP.actualBorderedInversePrecompositionAction P L.val M) (μ.map e.symm)
    rw [hBack]
    exact O
  refine ⟨cofiniteCoordinatesOfActualZeroSlice (F L), μ, hAtlas,
    hMass.symm ▸ hPos, hMass.symm ▸ hFinite, ?_⟩
  apply isProbabilityMeasure_iff.mpr
  simp only [Measure.smul_apply, smul_eq_mul, hMass, ENNReal.inv_mul_cancel hPos.ne' hFinite]

/-- External lengths on the actual unmarked face retain their literal
labels under all allowed re-markings. -/
def actualTotalModuliLength {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (Z : Set (Fin n)) : TotalModuli P Z → LengthFace n Z :=
  Quot.lift (fun ρ : TotalRepresentation P Z => ρ.val.1) (fun _ _ h => h.1)

theorem continuous_actualTotalModuliLength {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (Z : Set (Fin n)) :
    Continuous (actualTotalModuliLength P Z) := by
  apply (isQuotientMap_quot_mk (r := @TotalMarkingOrbit R n P Z)).continuous_iff.mpr
  exact continuous_fst.comp continuous_subtype_val

/-- The original normalized WP law defines a Markov kernel. Its external
length marginal is the point mass at the actual labelled input lengths. -/
theorem exists_actual_reference_WP_markov_kernel
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    (D : ReferencePants R P g) (Z : Set (Fin n)) :
    let M := actualGeometricMarkingGroup P
    ∃ (F : ∀ L : LengthFace n Z, BorderedWP.ClassicalFNCoordinates D L.val)
      (ν : ∀ L : LengthFace n Z, Measure (BorderedWP.Moduli P L.val))
      (K : Kernel (LengthFace n Z) (TotalModuli P Z)), IsMarkovKernel K ∧
      (∀ L, Nonempty (BorderedWP.OrbifoldMeasureCharts P (F L) M
        (BorderedWP.actualBorderedInversePrecompositionAction P L.val M) (ν L)) ∧
          0 < ν L univ ∧ ν L univ ≠ ⊤) ∧
      ∀ L, K L = (((ν L) univ)⁻¹ • ν L).map (moduliSlice P L) ∧
        (K L).map (actualTotalModuliLength P Z) = Measure.dirac L := by
  obtain ⟨F,ν,hChart,_,hMeas,hProb⟩ := exists_actual_reference_joint_WP_laws D Z
  let K : Kernel (LengthFace n Z) (TotalModuli P Z) :=
    ⟨fun L => (((ν L) univ)⁻¹ • ν L).map (moduliSlice P L),hMeas⟩
  refine ⟨F,ν,K,⟨hProb⟩,fun L => ⟨(hChart L).1,(hChart L).2.1,(hChart L).2.2.1⟩,
    fun L => ⟨rfl,?_⟩⟩
  let μ := ((ν L) univ)⁻¹ • ν L
  let : IsProbabilityMeasure μ := (hChart L).2.2.2
  change (μ.map (moduliSlice P L)).map (actualTotalModuliLength P Z) = Measure.dirac L
  rw [Measure.map_map (continuous_actualTotalModuliLength P Z).measurable
    (measurable_moduliSlice P L)]
  have he : actualTotalModuliLength P Z ∘ moduliSlice P L = fun _ => L := by
    funext x
    exact Quot.inductionOn x (fun _ => rfl)
  rw [he,Measure.map_const,measure_univ,one_smul]

/-- The actual auxiliary WP family uses the original complete-cusped chart,
marking action and full source measure at its all-zero boundary vector. -/
theorem exists_actual_reference_auxiliary_family
    {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry Ψ}
    {H : HyperbolicCurveGeometry G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {SB : SourceBundle A hc}
    {g n : ℕ} {st : WP.Stable g n} (S : ClassicalWPTypeSource SB g n st) :
    Nonempty (BorderedWP.ClassicalAuxiliaryFamily S) := by
  let l := classicalLift (Deck S.reference.val) S.reference.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck S.reference.val)
    S.reference.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck S.reference.val)
    S.reference.val.property.2
  exact BorderedWP.exists_actual_reference_auxiliary_family_of_length_sections S l
    (fun _ hL E ell => actual_reference_mixed_length_sections E hL ell)

end WP.V5.GenuineChildCut
