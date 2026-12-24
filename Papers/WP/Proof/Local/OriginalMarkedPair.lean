import Papers.WP.Proof.Local.OriginalPairRotate

/-! Read the two actual paths on a retained finite child, using its own leaf count. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open OrdinaryOffspring.MarkedSpatialShape
open StarFactor ChildLaw NativeLawClosure

local instance ownSpace : MeasurableSpace C(I, ℝ) := borel _
local instance ownBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

abbrev ContourPair := C(I, ℝ) × C(I, ℝ)

def ownPair (t : FiniteTree) : ContourPair :=
  (finiteNormalizedContourHeight t, signedPath t.1.numLeaves t)

theorem measurable_ownPair : Measurable ownPair := by
  apply measurable_finiteNormalizedContourHeight.prodMk
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  exact (measurable_signedPath s.numLeaves).comp (WP.V5.BC.measurable_sigma_inclusion s)

theorem conditioned_size_ae (m : ℕ) :
    ∀ᵐ t ∂conditionedChild m, t.1.numLeaves = m :=
  Measure.ae_smul_measure (ae_restrict_mem (measurableSet_childSize m)) _

theorem ownPair_law (n : ℕ) : leafProbability ownPair n = childPathProbability n := by
  apply ProbabilityMeasure.toMeasure_injective
  change (conditionedChild (n+1)).map ownPair = (conditionedChild (n+1)).map (childPath n)
  apply Measure.map_congr
  filter_upwards [conditioned_size_ae (n+1)] with t ht
  rw [ownPair,ht]
  rfl

def storedPair (k : ℕ) (d : FiniteForestSeed) : ContourPair :=
  markedRead ownPair 0 (jointCode (k+2) d)

theorem measurable_storedPair (k : ℕ) : Measurable (storedPair k) :=
  (measurable_markedRead measurable_ownPair 0).comp (measurable_jointCode _)

def selectedPairLaw (k : ℕ) : ProbabilityMeasure ContourPair :=
  (markedForest k).map (storedPair k)

theorem selectedPair_limit :
    Tendsto selectedPairLaw atTop (𝓝 scaledSnakeProbability) := by
  have h : Tendsto (leafProbability ownPair) atTop (𝓝 scaledSnakeProbability) := by
    rw [funext ownPair_law]
    exact original_half_joint_physical_limit
  have he : markedReadProbability ownPair 0 = selectedPairLaw := by
    funext k
    apply ProbabilityMeasure.toMeasure_injective
    change ((finiteConditionedForestLaw _).map (jointCode (k+2))).map
      (markedRead ownPair 0) = _
    rw [Measure.map_map (measurable_markedRead measurable_ownPair _) (measurable_jointCode _)]
    rfl
  rw [← he]
  exact markedRead_tendsto _ measurable_ownPair 0 _ h

end WP.V5.Brownian.BC.SelectedChildJoint
