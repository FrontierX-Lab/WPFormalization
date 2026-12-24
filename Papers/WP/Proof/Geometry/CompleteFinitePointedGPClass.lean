import Papers.WP.Proof.Geometry.CompleteFinitePointedGP
import Papers.WP.Proof.Geometry.CompactProperEndpoint.MetricTopology

/-! The metric class of the original global GP cost on complete
pointed finite measured spaces, with the continuous compact injection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory WP.V5.MeasuredGeometry
open scoped ENNReal NNReal

namespace WP.V5.MeasuredGeometry

/-- A complete pointed metric Borel space with finite mass. The
underlying metric and area are stored in the existing original type. -/
structure CompleteFinitePointed where
  point : PointedMeasured
  complete : CompleteSpace point
  finite : IsFiniteMeasure point.measure

instance (X : CompleteFinitePointed) : CompleteSpace X.point := X.complete

instance (X : CompleteFinitePointed) : IsFiniteMeasure X.point.measure := X.finite

@[instance_reducible] def completeFinitePointedGPMetric : PseudoMetricSpace CompleteFinitePointed where
  dist X Y := compactGP X.point Y.point
  dist_self X := complete_finite_pointed_gp_self X.point
  dist_comm X Y := complete_finite_pointed_gp_symm X.point Y.point
  dist_triangle X Y Z := complete_finite_pointed_gp_triangle X.point Y.point Z.point

/-- The metric quotient at zero original global GP distance. -/
def CompleteFiniteGP := @SeparationQuotient CompleteFinitePointed
  completeFinitePointedGPMetric.toUniformSpace.toTopologicalSpace

instance : MetricSpace CompleteFiniteGP :=
  @SeparationQuotient.instMetricSpace CompleteFinitePointed completeFinitePointedGPMetric

instance : MeasurableSpace CompleteFiniteGP := borel _

instance : BorelSpace CompleteFiniteGP := ⟨rfl⟩

def toCompleteFiniteGP (X : CompleteFinitePointed) : CompleteFiniteGP :=
  @SeparationQuotient.mk CompleteFinitePointed completeFinitePointedGPMetric.toUniformSpace.toTopologicalSpace X

@[simp] theorem completeFiniteGP_dist (X Y : CompleteFinitePointed) :
    dist (toCompleteFiniteGP X) (toCompleteFiniteGP Y) = compactGP X.point Y.point := rfl

def compactCompleteFinitePointed (X : CompactPointedMeasured) : CompleteFinitePointed where
  point := X.toPointedMeasured
  complete := by
    let _ : CompactSpace X := X.compact
    exact inferInstanceAs (CompleteSpace X)
  finite := X.finite

/-- The compact and global classes use the same physical root and measure. -/
def compactToCompleteFiniteGP : CompactGHP → CompleteFiniteGP :=
  Quot.lift (fun X => toCompleteFiniteGP (compactCompleteFinitePointed X)) (by
    intro X Y h
    obtain ⟨e,hRoot,hMass⟩ := h
    apply dist_eq_zero.mp
    rw [completeFiniteGP_dist]
    apply le_antisymm _ (compact_gp_nonneg _ _)
    apply rooted_gp_le_of_finite_projection X.toPointedMeasured Y.toPointedMeasured e.symm
      e.symm.isometry (by rw [← hRoot,e.symm_apply_apply]) e e.isometry.continuous.measurable hMass 0 le_rfl
    simp)

theorem compactToCompleteFiniteGP_mk (X : CompactPointedMeasured) :
    compactToCompleteFiniteGP (toCompactGHP X) =
      toCompleteFiniteGP (compactCompleteFinitePointed X) := rfl

/-- The same compact carriers included in global pointed GP depend
continuously on their original compact GHP class. -/
theorem lipschitz_compactToCompleteFiniteGP :
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    LipschitzWith 1 compactToCompleteFiniteGP := by
  intro instMetric
  let _ : MetricSpace CompactGHP := instMetric
  apply LipschitzWith.of_dist_le_mul
  intro a b
  refine Quot.inductionOn a ?_
  intro X
  refine Quot.inductionOn b ?_
  intro Y
  rw [NNReal.coe_one,one_mul]
  change compactGP X.toPointedMeasured Y.toPointedMeasured ≤ compactGHPDistance (toCompactGHP X) (toCompactGHP Y)
  have hRep : compactGHPDistance (toCompactGHP X) (toCompactGHP Y) =
      compactGHP X.toPointedMeasured Y.toPointedMeasured := CompactGHPQuotient.representative_inf_eq X Y
  rw [hRep]
  exact CompactMeasuredComparison.compactGP_le_compactGHP X Y

theorem measurable_compactToCompleteFiniteGP : Measurable compactToCompleteFiniteGP := by
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  exact lipschitz_compactToCompleteFiniteGP.continuous.measurable

end WP.V5.MeasuredGeometry
