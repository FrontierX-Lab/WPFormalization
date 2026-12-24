import Papers.WP.Proof.Local.OriginalMarkedRecoding
import Papers.WP.Proof.Local.OriginalSplicePlanar
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourSignedLabelModulus

/-! A single deterministic budget for interpolation and pruning at the published angle cutoff. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.FiniteForestCoding
open Common CyclicReroot VertexRoot StarFactor SelectedChildJoint FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal FiniteUniformRootMark RootPrefixGeometry NativeTVApplication
open WP.V5.Brownian.BC.Geometry OrdinaryOffspring.MarkedSpatialShape
open Common.Followup WPQStarClassCoupling WP.V5.Brownian.TangentCoding Metric

open RawOrdinaryContour
open private strict_rerooted_physical_forest from
  Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRetainedChildPlanarHeightApproximation

def jumpCost (N : ℕ) :=
  signedScale N * (2 * (2 * Real.log (Real.pi / (2 * originalContourAngleCutoff N))))

theorem jumpCost_limit : Tendsto jumpCost atTop (𝓝 0) :=
  original_signed_label_cutoff_scale_vanishes

theorem cutoff_bound (n : ℕ) (hn : 0 < n) :
    originalContourAngleCutoff n ≤ Real.pi / 2 := by
  unfold originalContourAngleCutoff
  have hRealN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hCube : (2 : ℝ) ≤ ((n : ℝ) + 1)^3 := calc
    2 ≤ (2 : ℝ)^3 := by norm_num
    _ ≤ ((n : ℝ) + 1)^3 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hCube

theorem jumpCost_nonneg (N : ℕ) (hn : 0 < N) : 0 ≤ jumpCost N := by
  have hp := originalContourAngleCutoff_pos N
  have h := cutoff_bound N hn
  have hL : 0 ≤ Real.log (Real.pi / (2 * originalContourAngleCutoff N)) :=
    Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
  unfold jumpCost signedScale
  positivity

theorem strict_signed_error (N : ℕ) (t : FiniteTree) (ht : StrictAdmissible 0 t.1 t.2)
    (hN : t.1.numLeaves = N)
    (hGood : t ∉ originalContourSmallAngleEvent (originalContourAngleCutoff N)) (s : I) :
    |signedPath N t s - signedValue N t s| ≤ 4 * jumpCost N := by
  let T : StrictFiniteTree 0 := ⟨t,ht⟩
  have hp := originalContourAngleCutoff_pos N
  have hc := cutoff_bound N (hN ▸ t.1.numLeaves_pos)
  rw [signedPath_strict N T,signedValue,
    finiteSignedLabelVisitValue_eq_actualOrdinaryContourLabelValue T]
  apply continuous_actual_ordinary_label_error N T _ _ s
  intro a b hab
  rw [← hN] at hab
  have h := actualOrdinaryContourLabelValue_mesh_modulus T _ hp hc hGood a b hab
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((N : ℝ)+1)^(-(1/4:ℝ)))]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
    (by unfold jumpCost signedScale; ring)

end WP.V5.Brownian.BC.FiniteForestCoding
