import Papers.WP.Proof.Local.MarkedSignedIndex

/-! Use the exact normalization of the published physical label path. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

def signedScale (N : ℕ) := ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ))

def signedValue (N : ℕ) (t : FiniteTree) (x : I) :=
  signedScale N * finiteSignedLabelVisitValue t x

theorem signedScale_contract {N : ℕ} (hn : 0 < N) (a b : ℝ) :
    |signedScale N * a - signedScale N * b| ≤
      |(N : ℝ) ^ (-(1 / 4 : ℝ)) * a - (N : ℝ) ^ (-(1 / 4 : ℝ)) * b| := by
  rw [signedScale,← mul_sub,← mul_sub,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((N : ℝ)+1) ^ (-(1 / 4 : ℝ))),
    abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)))]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity)
    (le_add_of_nonneg_right zero_le_one) (by norm_num)) (abs_nonneg _)

theorem signedValue_label (t : FiniteTree) (x : I) :
    finiteSignedLabelVisitValue t x =
      ((trace (.inl t) ((finiteContourEdgeVisits t).get (signedIndex t x)).1).map
        Prod.snd).getD 0 :=
    by
  have he := (signedIndex t x).isLt
  unfold finiteSignedLabelVisitValue finiteContourSignedVisitLabels
  simp only [List.length_map,List.getElem?_map]
  change ((Option.map _ ((finiteContourEdgeVisits t)[(signedIndex t x).val]?))).getD 0 = _
  rw [List.getElem?_eq_getElem he]
  rfl

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
