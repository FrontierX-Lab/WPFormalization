import Papers.WP.Proof.Critical.ShortConfigurationRecordingArcs

/-! Actual metric-tube excursions of the original projected primitive axes.
There is no SL preimage, free-lift assumption or desired counting field. -/
noncomputable section
universe u v
namespace WP.V5.Stage1.CollarExcursions
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry Set Metric

/-- Actual parameter preimage of the width-w metric tube about the same trace. -/
def tubeParameters (B : BorderedGeometry.{u,v}) (α β : B.curves.Primitive) (w : ℝ) : Set ℝ :=
  {t | infDist (curveParam B β t) (B.curves.trace α) < w}

lemma tubeParameters_isOpen (B : BorderedGeometry.{u,v})
    (α β : B.curves.Primitive) (w : ℝ) : IsOpen (tubeParameters B α β w) := by
  exact isOpen_lt ((continuous_infDist_pt _).comp
    (WP.Critical.ShortConfiguration.curveParam_lipschitz B β).continuous) continuous_const

lemma tube_distance_le_parameter_distance (B : BorderedGeometry.{u,v})
    (α β : B.curves.Primitive) (s : ℝ) (hs : curveParam B β s ∈ B.curves.trace α)
    (t : ℝ) : infDist (curveParam B β t) (B.curves.trace α) ≤ |t-s| := by
  refine (infDist_le_dist_of_mem hs).trans ?_
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using
    (WP.Critical.ShortConfiguration.curveParam_lipschitz B β).dist_le_mul t s

/-- A genuine short projected axis arc about a crossing stays inside the
same actual metric tube. The real parameters may cross the period endpoint. -/
lemma central_arc_in_tube (B : BorderedGeometry.{u,v}) (α β : B.curves.Primitive)
    (w s : ℝ) (hs : curveParam B β s ∈ B.curves.trace α) :
    Ioo (s-w) (s+w) ⊆ tubeParameters B α β w := by
  intro t ht
  exact (tube_distance_le_parameter_distance B α β s hs t).trans_lt
    (abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)

lemma outside_tube_parameter_distance (B : BorderedGeometry.{u,v})
    (α β : B.curves.Primitive) (w s : ℝ)
    (hs : curveParam B β s ∈ B.curves.trace α) (t : ℝ)
    (ht : t ∉ tubeParameters B α β w) : w ≤ |t-s| := by
  exact (not_lt.mp ht).trans (tube_distance_le_parameter_distance B α β s hs t)

/-- An actual axis arc with both endpoints outside the same width-w tube
and a crossing between them has parameter length at least 2w. This does not
assume or assert that a counted family of such arcs has been constructed. -/
lemma crossing_arc_length_lower (B : BorderedGeometry.{u,v})
    (α β : B.curves.Primitive) (w a s b : ℝ)
    (hs : curveParam B β s ∈ B.curves.trace α)
    (has : a ≤ s) (hsb : s ≤ b)
    (ha : a ∉ tubeParameters B α β w) (hb : b ∉ tubeParameters B α β w) :
    2*w ≤ b-a := by
  have hl := outside_tube_parameter_distance B α β w s hs a ha
  have hr := outside_tube_parameter_distance B α β w s hs b hb
  rw [abs_of_nonpos (by linarith : a-s ≤ 0)] at hl
  rw [abs_of_nonneg (by linarith : 0 ≤ b-s)] at hr
  linarith

end WP.V5.Stage1.CollarExcursions
