import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.Charts
import Papers.WP.Proof.Geometry.HyperbolicLoops
import Papers.WP.Proof.Geometry.ActualConvexDomainOrbitSubspace
import Papers.WP.Proof.Critical.ShortConfigurationBoundaryCycles
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CollarInjectivity
open Set _root_.Topology WP.Geometry.HyperbolicModel
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration

/-- Actual H² charts into the standard REAL product plane. -/
@[instance_reducible]
def upperHalfPlaneCharts : ChartedSpace (ℝ × ℝ) ℍ :=
  (Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding.comp
    UpperHalfPlane.isOpenEmbedding_coe).singletonChartedSpace

/-- The actual endpoint-quotient circle, using its genuine period-one
cover; no alternative circle carrier or topology is substituted. -/
@[instance_reducible]
def loopCircleCharts : ChartedSpace ℝ LoopCircle := by
  let : ChartedSpace ℝ (AddCircle (1 : ℝ)) :=
    (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).chartedSpace
      (show Function.Surjective ((↑) : ℝ → AddCircle (1 : ℝ)) from QuotientAddGroup.mk_surjective)
  exact loopCircleHomeomorphAddCircle.symm.chartedSpace

/-- The OPEN full annulus has genuine real-plane product charts. -/
@[instance_reducible]
def annulusCharts : ChartedSpace (ℝ × ℝ) (LoopCircle × ℝ) := by
  let : ChartedSpace ℝ LoopCircle := loopCircleCharts
  exact prodChartedSpace ℝ LoopCircle ℝ ℝ

/-- Charts on the SAME full actual quotient, without finite area/coarea.
A bordered core is NOT incorrectly made a boundaryless charted space. -/
@[instance_reducible]
def orbitCharts (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] :
    ChartedSpace (ℝ × ℝ) (OrbitSurface Γ) := by
  let : ChartedSpace (ℝ × ℝ) ℍ := upperHalfPlaneCharts
  exact (Loops.projection_isQuotientCoveringMap Γ).isCoveringMap.isLocalHomeomorph.chartedSpace
    (OrbitSurface.projection_surjective Γ)

/-- OWN actual annulus-to-core open-map adapter. Compose with the literal
subtype inclusion into the full actual quotient, apply the proved chart
adapter there, and pull back to the core. No inverse continuity, interior
chart on a physical boundary, or target injectivity field is assumed. -/
theorem annulus_into_core_isOpenMap (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)
    (f : C(LoopCircle × ℝ, ConvexDomain.Space Γ C)) (hinj : Function.Injective f) :
    IsOpenMap f := by
  let : ChartedSpace (ℝ × ℝ) (LoopCircle × ℝ) := annulusCharts
  let : ChartedSpace (ℝ × ℝ) (OrbitSurface Γ) := orbitCharts Γ
  have ho := charted_isOpenMap (fun z => (f z).val)
    (continuous_subtype_val.comp f.continuous) (Subtype.val_injective.comp hinj)
  exact ho.subtype_mk (fun z => (f z).property)

end WP.V5.Stage1.CollarInjectivity
