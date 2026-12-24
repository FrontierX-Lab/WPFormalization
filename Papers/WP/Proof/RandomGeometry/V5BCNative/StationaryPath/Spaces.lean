import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryFullStep.Minorization
import Papers.WP.Proof.Probability.V5SpineClassical.ShiftErgodic

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryPath
open Common SpineKernel StationaryLabelPair StationaryNoncoboundary StationaryFullStep
/-- The existing sigma-of-Euclidean-cells measurable space is its actual
countable disjoint-union Borel space; no replacement measurable structure. -/
instance finiteTree_opensMeasurable : OpensMeasurableSpace FiniteTree where
  borel_le := by
    apply MeasurableSpace.generateFrom_le
    intro A hA
    change MeasurableSet[⨅ s : Shape, (inferInstance : MeasurableSpace (Coordinates s)).map (Sigma.mk s)] A
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro s
    exact (isOpen_sigma_iff.mp hA s).measurableSet

instance finiteTree_borel : BorelSpace FiniteTree := by
  constructor
  refine le_antisymm ?_ OpensMeasurableSpace.borel_le
  intro A hA
  have hf (s : Shape) : MeasurableSet ((Sigma.mk s : Coordinates s → FiniteTree) ⁻¹' A) :=
    MeasurableSpace.measurableSet_iInf.mp hA s
  have hi (s : Shape) : MeasurableSet[borel FiniteTree]
      ((Sigma.mk s : Coordinates s → FiniteTree) '' ((Sigma.mk s) ⁻¹' A)) := by
    let : MeasurableSpace FiniteTree := borel FiniteTree
    let : BorelSpace FiniteTree := ⟨rfl⟩
    exact Topology.IsOpenEmbedding.sigmaMk.measurableEmbedding.measurableSet_image.mpr (hf s)
  have he : A=⋃ s : Shape, (Sigma.mk s : Coordinates s → FiniteTree) '' ((Sigma.mk s) ⁻¹' A) := by
    ext t
    constructor
    · intro ht
      exact mem_iUnion.mpr ⟨t.1,⟨t.2,ht,rfl⟩⟩
    · intro ht
      obtain ⟨s,x,hx,rfl⟩ := mem_iUnion.mp ht
      exact hx
  rw [he]
  exact MeasurableSet.iUnion hi

instance fullStep_standardBorel : StandardBorelSpace SpineStep := by
  infer_instance

end WP.V5.Brownian.BC.StationaryPath
