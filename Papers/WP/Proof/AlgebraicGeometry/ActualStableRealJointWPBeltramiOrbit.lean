import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiDifferences
import Papers.WP.Proof.Geometry.CayleyAreaChange

/-! An invariant four - point expression for the square trace of a real Möbius transformation. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicArea
open scoped MatrixGroups UpperHalfPlane

def detects (k x y z t : ℂ) : Prop :=
  (z - x) * (t - y) = k * (y - x) * (t - z)

private theorem detects_iterates {a b c d x y z t : ℂ} (h : a * d - b * c = 1)
    (hy : y * (c * x + d) = a * x + b) (hz : z * (c * y + d) = a * y + b)
    (ht : t * (c * z + d) = a * z + b) (hn : c * y + d ≠ 0) (hm : c * z + d ≠ 0) :
    detects ((a + d) ^ 2) x y z t := by
  have hz' : (z - x) * (c * y + d) = (a + d) * (y - x) := by linear_combination hz - hy
  have ht' : (t - y) * (c * z + d) = (a + d) * (z - y) := by linear_combination ht - hz
  have hd : (t - z) * (c * z + d) * (c * y + d) = z - y := by
    linear_combination (c * y + d) * ht - (c * z + d) * hz + (z - y) * h
  unfold detects
  apply mul_right_cancel₀ (mul_ne_zero hm hn)
  calc
    _ = ((z - x) * (c * y + d)) * ((t - y) * (c * z + d)) := by ring
    _ = _ := by rw [hz', ht', ← hd]; ring

private theorem next (A : SL(2, ℝ)) (w : ℍ) :
    ((A • w : ℍ) : ℂ) * (A 1 0 * (w : ℂ) + A 1 1) = A 0 0 * (w : ℂ) + A 0 1 := by
  have hn : (A 1 0 : ℂ) * w + A 1 1 ≠ 0 := UpperHalfPlane.denom_ne_zero A w
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  exact div_mul_cancel₀ _ hn

theorem orbit (A : SL(2, ℝ)) (w : ℍ) :
    detects ((↑(Matrix.trace A.val) : ℂ) ^ 2) w (A • w : ℍ) (A • A • w : ℍ)
      (A • A • A • w : ℍ) := by
  have hd : (A 0 0 : ℂ) * A 1 1 - A 0 1 * A 1 0 = 1 := by
    exact_mod_cast (show A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 by
      simpa only [Matrix.det_fin_two] using A.property)
  rw [Matrix.trace_fin_two, ofReal_add]
  exact detects_iterates hd (next A w) (next A _) (next A _)
    (UpperHalfPlane.denom_ne_zero A _) (UpperHalfPlane.denom_ne_zero A _)

theorem detects_post {k x y z t : ℂ} (h : detects k x y z t)
    (f : ℂ → ℂ) (D : ℂ → ℂ) (u : ℂ)
    (he : ∀ a b, D a ≠ 0 → D b ≠ 0 →
      f a - f b = u * (a - b) / (D a * D b))
    (hx : D x ≠ 0) (hy : D y ≠ 0) (hz : D z ≠ 0) (ht : D t ≠ 0) :
    detects k (f x) (f y) (f z) (f t) := by
  unfold detects at *
  rw [he _ _ hz hx, he _ _ ht hy, he _ _ hy hx, he _ _ ht hz]
  field_simp
  linear_combination u ^ 2 * h

end WP.Analysis.PlanarRegularity.Beltrami
