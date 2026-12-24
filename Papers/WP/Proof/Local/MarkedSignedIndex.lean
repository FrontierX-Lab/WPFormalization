import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualSignedLabelSpliceClocks
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalContourWeakLimit

/-! Control the exact reflected clock, including switches and the right endpoint. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

theorem signedIndex_near {D : ℕ} (hD : 0 < D) (x : I) :
    |((originalSignedLabelVisitIndex D x : ℝ) + 1) / D - (x : ℝ)| ≤ 1 / (D : ℝ) := by
  have hp : 0 < (D : ℝ) := by positivity
  let y := (D : ℝ) * (1 - (x:ℝ))
  have hy : 0 ≤ y := mul_nonneg hp.le (sub_nonneg.mpr x.property.2)
  have he : ⌈y⌉₊ ≤ D := Nat.ceil_le.mpr
    (mul_le_of_le_one_right hp.le (sub_le_self _ x.property.1))
  have hu := Nat.ceil_lt_add_one hy
  have hl := Nat.le_ceil y
  rw [originalSignedLabelVisitIndex, Nat.cast_min, Nat.cast_sub hD, Nat.cast_one,
    Nat.cast_sub he,div_sub' hp.ne',abs_div, abs_of_pos hp]
  refine div_le_div_of_nonneg_right ?_ hp.le
  dsimp [y] at hu hl
  rcases le_total ((D:ℝ) - ⌈y⌉₊) ((D:ℝ) - 1) with h|h
  · rw [min_eq_left h]
    exact abs_le.mpr ⟨by dsimp [y]; linarith,by dsimp [y]; linarith⟩
  rw [min_eq_right h]
  dsimp [y] at h hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem signedClock_length_pos (t : FiniteTree) : 0 < (finiteContourEdgeVisits t).length := by
  rw [finiteContourEdgeVisits_length]
  have := t.1.numLeaves_pos
  omega

def signedIndex (t : FiniteTree) (x : I) : Fin (finiteContourEdgeVisits t).length :=
  ⟨_,originalSignedLabelVisitIndex_lt _ (signedClock_length_pos t) x⟩

theorem signedTime_near (t : FiniteTree) (x : I) :
    dist (physicalVisitEndTime t (signedIndex t x)) x ≤ 1 / (t.1.numLeaves : ℝ) := by
  have hn := t.1.numLeaves_pos
  have hh : t.1.numLeaves ≤ (finiteContourEdgeVisits t).length := by
    rw [finiteContourEdgeVisits_length]; omega
  rw [Subtype.dist_eq,Real.dist_eq]
  exact (signedIndex_near (signedClock_length_pos t) x).trans
    (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hh))

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
