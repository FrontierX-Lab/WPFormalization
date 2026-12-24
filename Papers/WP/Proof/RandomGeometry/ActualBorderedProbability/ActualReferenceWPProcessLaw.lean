import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferenceWPProbabilityFamily
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.TotalPrimitiveLengthMeasure
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualZeroFrickeRootedPrimitiveLengthLaw

/-! The physical primitive process and rooted surface laws of the actual
labelled WP probability, sampled from their common original quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.SurfaceRooting
open WP.V5.Local.BorderedWP (actualZeroSliceIdentification actualZeroFrickeRootedPrimitiveLengthLaw
  actual_zeroFrickeRootedPrimitiveLengthLaw_probability actualPrimitiveLengthMeasure)

/-- On every actual original boundary-length face, the primitive length
process kernel is sampled from the same normalized WP measure as the moduli
point. Its fibre is the literal physical length law for that slice. -/
theorem exists_actual_reference_WP_primitive_length_process_kernel
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    (D : ReferencePants R P g) (Z : Set (Fin n)) :
    let M := actualGeometricMarkingGroup P
    ∃ (F : ∀ L : LengthFace n Z, BorderedWP.ClassicalFNCoordinates D L.val)
      (ν : ∀ L : LengthFace n Z, Measure (BorderedWP.Moduli P L.val))
      (K : Kernel (LengthFace n Z) (TotalModuli P Z)), IsMarkovKernel K ∧
      IsMarkovKernel (K.map (totalActualPrimitiveLengthMeasure P Z)) ∧
      (∀ L, Nonempty (BorderedWP.OrbifoldMeasureCharts P (F L) M
        (BorderedWP.actualBorderedInversePrecompositionAction P L.val M) (ν L)) ∧
          0 < ν L univ ∧ ν L univ ≠ ⊤) ∧
      ∀ L, K L = ((ν L univ)⁻¹ • ν L).map (moduliSlice P L) ∧
        K.map (totalActualPrimitiveLengthMeasure P Z) L =
          ((ν L univ)⁻¹ • ν L).map (actualPrimitiveLengthMeasure P L.val) := by
  obtain ⟨F,ν,K,hK,hCharts,hExact⟩ := exists_actual_reference_WP_markov_kernel D Z
  let : IsMarkovKernel K := hK
  have hf := measurable_totalActualPrimitiveLengthMeasure P Z
  have hMarkov : IsMarkovKernel (K.map (totalActualPrimitiveLengthMeasure P Z)) := by
    constructor
    intro L
    rw [Kernel.map_apply _ hf]
    exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine ⟨F,ν,K,hK,hMarkov,hCharts,fun L => ⟨(hExact L).1,?_⟩⟩
  rw [Kernel.map_apply _ hf,(hExact L).1,Measure.map_map hf (measurable_moduliSlice P L)]
  congr 1
  funext x
  exact totalActualPrimitiveLengthMeasure_moduliSlice P Z L x

/-- The all-cusp area-and-angle rooted law uses the all-zero member of the
same actual WP family that supplies every primitive length process fibre. -/
theorem exists_actual_reference_WP_rooted_primitive_law
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    (D : ReferencePants R P g) :
    let Z : Set (Fin n) := univ
    let L₀ := zeroFace n
    let M := actualGeometricMarkingGroup P
    ∃ (F : ∀ L : LengthFace n Z, BorderedWP.ClassicalFNCoordinates D L.val)
      (ν : ∀ L : LengthFace n Z, Measure (BorderedWP.Moduli P L.val))
      (K : Kernel (LengthFace n Z) (Measure ℝ)),
      IsMarkovKernel K ∧
      (∀ L, Nonempty (BorderedWP.OrbifoldMeasureCharts P (F L) M
        (BorderedWP.actualBorderedInversePrecompositionAction P L.val M) (ν L)) ∧
          0 < ν L univ ∧ ν L univ ≠ ⊤) ∧
      (∀ L, K L = ((ν L univ)⁻¹ • ν L).map (actualPrimitiveLengthMeasure P L.val)) ∧
      let μ := (ν L₀ univ)⁻¹ • ν L₀
      let law := actualZeroFrickeRootedPrimitiveLengthLaw P (ν L₀)
      IsProbabilityMeasure law ∧ law.fst = K L₀ ∧
        law.snd = μ.bind (zeroFrickeRootLaw P (actualZeroSliceIdentification P)) := by
  obtain ⟨F,ν,K,_,hK,hCharts,hExact⟩ :=
    exists_actual_reference_WP_primitive_length_process_kernel D univ
  let L₀ := zeroFace n
  obtain ⟨⟨O⟩,_,hFinite⟩ := hCharts L₀
  obtain ⟨hProb,hFirst,hRoot⟩ := actual_zeroFrickeRootedPrimitiveLengthLaw_probability P O hFinite
  exact ⟨F,ν,K.map (totalActualPrimitiveLengthMeasure P univ),hK,hCharts,
    fun L => (hExact L).2, hProb, hFirst.trans (hExact L₀).2.symm, hRoot⟩

end WP.V5.GenuineChildCut
