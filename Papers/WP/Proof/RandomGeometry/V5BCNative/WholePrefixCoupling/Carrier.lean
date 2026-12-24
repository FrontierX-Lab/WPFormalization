import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixCoupling.Carrier
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.RawTrajectory
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Actual whole finite-marked-tree and strict trajectory Borel carriers.
Their finite angle coordinates are continuous and their indices countable.
No arbitrary random-model space is inserted into the coupling statement. -/
noncomputable section
namespace WP.V5.Brownian.BC.WholePrefixCoupling
open Common NativePrefixCoupling SourceConstruction MeasureTheory MeasurableSpace Set

instance markedFiniteTree_borel : BorelSpace MarkedFiniteTree := by
  constructor
  apply le_antisymm
  · intro A hA
    have hc (s : Shape) : MeasurableSet (Sigma.mk s ⁻¹' A) := (measurableSet_iInf.mp hA) s
    change MeasurableSet[borel MarkedFiniteTree] A
    let : MeasurableSpace MarkedFiniteTree := borel MarkedFiniteTree
    let : BorelSpace MarkedFiniteTree := ⟨rfl⟩
    have he : A=⋃ s : Shape,Sigma.mk s '' (Sigma.mk s ⁻¹' A) := by
      ext q
      constructor
      · intro hq;exact mem_iUnion.mpr ⟨q.1,⟨q.2,hq,rfl⟩⟩
      · intro hq
        obtain ⟨s,x,hx,he⟩ := mem_iUnion.mp hq
        exact he ▸ hx
    rw [he]
    exact MeasurableSet.iUnion (fun s =>
      (Topology.IsOpenEmbedding.sigmaMk (i := s)).measurableEmbedding.measurableSet_image.mpr (hc s))
  · apply MeasurableSpace.generateFrom_le
    intro A hA
    exact measurableSet_iInf.mpr (fun s => (isOpen_sigma_iff.mp hA s).measurableSet)

instance markedFiniteTree_standardBorel : StandardBorelSpace MarkedFiniteTree := by
  unfold MarkedFiniteTree
  infer_instance

instance trajectory_standardBorel : StandardBorelSpace Trajectory := by
  unfold Trajectory
  infer_instance

instance spine_standardBorel (θ : ℝ) : StandardBorelSpace (Spine θ) :=
  (measurableSet_validTrajectory θ).standardBorel

end WP.V5.Brownian.BC.WholePrefixCoupling
