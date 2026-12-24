import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFourInvariant

/-! A peripheral cannot be the product of two conjugate positive copies of one waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates

local notation "SL₂" => SL(2, ℝ)
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))

theorem mark_trace (A B : SL₂) : tr(A * B) + tr(A * B⁻¹) = tr A * tr B := by
  change Matrix.trace (A.val * B.val) + Matrix.trace (A.val * Matrix.adjugate B.val) = _
  simp [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem mark_trace_pair (A B : SL₂) :
    tr(A * B) * tr(A * B⁻¹) = (tr B) ^ 2 + tr(A * B * A * B⁻¹) - 2 := by
  have h := mark_trace (A * B) (A * B⁻¹)
  have h' := mark_trace B B
  rw [← mul_assoc, show A * B * (A * B⁻¹)⁻¹ = A * (B * B) * A⁻¹ from by group,
    trace_conjugate] at h
  rw [mul_inv_cancel, show tr(1 : SL₂) = 2 by
    norm_num [Matrix.trace_fin_two]] at h'
  rw [← h, sq]
  linarith only [h']

theorem mark_smaller (A B : SL₂) (hB : 2 ≤ |tr B|)
    (h : |tr(A * B * A * B⁻¹)| = 2) :
    |tr A| * |tr(A * B)| ≤ 2 * |tr B| ∨ |tr A| * |tr(A * B⁻¹)| ≤ 2 * |tr B| := by
  let x := |tr B|
  let y := |tr(A * B)|
  let z := |tr(A * B⁻¹)|
  let c := |tr A|
  have h₁ : c * x ≤ y + z := by
    unfold c x y z
    rw [← abs_mul, ← mark_trace]
    exact abs_add_le _ _
  have h₂ : y * z ≤ x ^ 2 := by
    unfold x y z
    rw [← abs_mul, mark_trace_pair, sq_abs, abs_le]
    have hh := abs_le.mp h.le
    have hx : 4 ≤ (tr B) ^ 2 := by
      rw [← sq_abs]
      nlinarith only [hB]
    constructor <;> linarith
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hB
  have aux (p q : ℝ) (hp : 0 ≤ p) (hl : c * x ≤ q + q) (hq : p * q ≤ x ^ 2) :
      c * p ≤ 2 * x := by
    apply le_of_mul_le_mul_right _ hx
    nlinarith only [mul_le_mul_of_nonneg_left hl hp, hq]
  rcases le_total y z with hy | hy
  · exact Or.inl (aux y z (abs_nonneg _) (by linarith) h₂)
  exact Or.inr (aux z y (abs_nonneg _) (by linarith) ((mul_comm z y).trans_le h₂))

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
