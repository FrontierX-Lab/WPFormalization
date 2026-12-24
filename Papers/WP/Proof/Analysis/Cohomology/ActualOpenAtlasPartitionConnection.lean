import Papers.WP.Proof.Analysis.Cohomology.ActualComplexLinePartitionConnection
import Papers.WP.Proof.Analysis.Cohomology.ActualComplexLineSmoothGauge
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasLineCurvature

/-! Construction of the actual smooth connection from local line frames and
an invariant finite partition subordinate to their domains. -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped BigOperators ContDiff Topology

namespace WP.Geometry.Cohomology

variable {ι A E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]

/-- Chart presentations of local gauges and a subordinate partition of unity. -/
structure OpenComplexLinePartition {C : OpenSmoothChartArrows ι A E}
    (L : OpenComplexLineFrames C) (J : Type) [Fintype J] where
  weight : ι → J → E → ℝ
  weightSmooth : ∀ i j, ContDiffOn ℝ ∞ (weight i j) (C.chart i)
  weightSum : ∀ i x, x ∈ C.chart i → ∑ j, weight i j x = 1
  weightInvariant : ∀ a x, x ∈ C.overlap a → ∀ j,
    weight (C.source a) j x = weight (C.target a) j (C.arrow a x)
  domain : ι → J → Set E
  domainOpen : ∀ i j, IsOpen (domain i j)
  weightZero : ∀ i j x, x ∈ C.chart i → x ∉ domain i j → weight i j =ᶠ[𝓝 x] 0
  gauge : ι → J → E → ℂ
  gaugeSmooth : ∀ i j, ContDiffOn ℝ ∞ (gauge i j) (domain i j)
  gaugeNonzero : ∀ i j x, x ∈ domain i j → gauge i j x ≠ 0
  gaugeOverlap : ∀ a x, x ∈ C.overlap a → ∀ j, weight (C.source a) j x ≠ 0 →
    gauge (C.source a) j =ᶠ[𝓝 x]
      fun y => L.changeFrame a y * gauge (C.target a) j (C.arrow a y)

namespace OpenComplexLinePartition

variable {C : OpenSmoothChartArrows ι A E} {L : OpenComplexLineFrames C}

/-- The partition-weighted local logarithmic forms give a connection on the
actual line, with the full overlap law of the original chart arrows. -/
def connection (P : OpenComplexLinePartition L J) : OpenComplexLineConnection C L where
  localForm i := complexLinePartitionConnection (P.weight i) (P.gauge i)
  smooth i := by
    unfold complexLinePartitionConnection
    exact ContDiffOn.sum fun j _ => contDiffOn_weightedComplexLineGaugeForm
      (P.domainOpen i j) (P.weightSmooth i j) (P.gaugeSmooth i j)
      (P.gaugeNonzero i j) (P.weightZero i j)
  changeLocal a x hx := by
    have hArrow := (C.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)
    have hFrame := (L.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)
    refine complexLinePartitionConnection_overlap (C.arrow a) (L.changeFrame a)
      (P.weight (C.source a)) (P.weight (C.target a))
      (P.gauge (C.source a)) (P.gauge (C.target a))
      (hArrow.differentiableAt (by simp)) (hFrame.differentiableAt (by simp)) (L.nonzero a x hx)
      (P.weightInvariant a x hx) (P.weightSum (C.source a) x (C.overlapSub a hx)) ?_
    intro j hWeight
    have hTargetWeight : P.weight (C.target a) j (C.arrow a x) ≠ 0 := by
      rwa [← P.weightInvariant a x hx j]
    have hDomain : C.arrow a x ∈ P.domain (C.target a) j := by
      by_contra h
      exact hTargetWeight (P.weightZero (C.target a) j _ (C.mapsTo a hx) h).self_of_nhds
    have hSmooth := (P.gaugeSmooth (C.target a) j).contDiffAt
      ((P.domainOpen (C.target a) j).mem_nhds hDomain)
    exact ⟨hSmooth.differentiableAt (by simp), P.gaugeNonzero (C.target a) j _ hDomain,
      P.gaugeOverlap a x hx j hWeight⟩

end OpenComplexLinePartition

end WP.Geometry.Cohomology
