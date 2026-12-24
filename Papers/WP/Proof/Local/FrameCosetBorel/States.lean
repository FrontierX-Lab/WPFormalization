import Papers.WP.Proof.Local.FullWindowSupport.Coherence
import Papers.WP.Proof.Local.WindowProbability.Classical.ConfigurationSpace
import Papers.WP.Proof.Local.SamplingCounting.Primitive

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Topology
namespace WP.V5.Local.FrameCoset
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.WindowGroup WP.V5.Local.WindowSupport WP.V5.Local.SamplingCounting

/-- The ORIGINAL SurfaceGroup sigma is standard Borel. Only a compatible
Polish topology is constructed inside this proof; its original Chabauty
subspace topology is not asserted to be Polish. -/
theorem actual_surfaceGroup_standardBorel : StandardBorelSpace SurfaceGroup := by
  let : StandardBorelSpace (Configuration PSL2) := WindowProbability.Classical.actualConfiguration_standardBorel
  let : StandardBorelSpace ValidWindows := measurableSet_finiteWindowRelations.standardBorel
  let e := fullWindowsMeasurableEquiv
  let := upgradeStandardBorel ValidWindows
  let t : TopologicalSpace SurfaceGroup := TopologicalSpace.induced e inferInstance
  let : BorelSpace SurfaceGroup := e.measurableEmbedding.borelSpace ⟨rfl⟩
  let : PolishSpace SurfaceGroup := e.toEquiv.polishSpace_induced
  exact ⟨t,inferInstance,inferInstance⟩

/-- Full actual membership, including identity and all powers, is Borel. -/
theorem measurableSet_surface_membership :
    MeasurableSet {p : SurfaceGroup × PSL2 | p.2∈p.1.val.group} := by
  have h := ((measurableSet_singleton 0).preimage (measurable_rootCount 1)).compl
  convert h using 1
  ext p
  simp only [mem_ofPred_eq,mem_compl_iff,mem_preimage,mem_singleton_iff,
    rootCount_one_zero_iff,not_not]

end WP.V5.Local.FrameCoset
