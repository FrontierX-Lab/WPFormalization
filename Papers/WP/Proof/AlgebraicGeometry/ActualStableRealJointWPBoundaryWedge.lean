import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryCombined

/-! Axis-wise bounds for the exterior derivative of a weighted difference of one-forms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical


open ContinuousAlternatingMap
namespace Boundary

variable {d : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge
open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
local notation "J" => SmoothCurves.rotation d
variable {f : RealModel d → ℝ} {x : RealModel d}

theorem linear_bound {q : Alt d 1} {B : ℝ} (hq : ‖q‖ ≤ B) (u : E) :
    ‖q ![u]‖ ≤ B * ‖u‖ := by
  simpa only [Fin.prod_univ_one,Matrix.cons_val_zero] using
    ((q.le_opNorm ![u]).trans (mul_le_mul_of_nonneg_right hq (by positivity)))

theorem alternating_bound {q : Alt d 2} {B : ℝ} (hq : ‖q‖ ≤ B) (hB : 0 ≤ B) (u v : E) :
    2 * ‖q ![u,v]‖ ≤ B * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have h := (q.le_opNorm ![u,v]).trans (mul_le_mul_of_nonneg_right hq (by positivity))
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  linarith only [h,mul_nonneg hB (sq_nonneg (‖u‖ - ‖v‖))]

theorem square_difference (a b : ℝ) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simp only [Real.norm_eq_abs,sq_abs]
  linarith only [sq_nonneg (a + b)]

theorem wedge_product (q : E →L[ℝ] ℝ) (a : Alt d 1) (u v : E) :
    realModelOneWedge q a ![u,v] = q u * a ![v] - q v * a ![u] := by
  have hu : (1 : Fin 2).removeNth ![u,v] = ![u] := by
    funext i
    fin_cases i
    rfl
  have hv : (0 : Fin 2).removeNth ![u,v] = ![v] := by
    funext i
    fin_cases i
    rfl
  rw [realModelOneWedge_apply,Fin.sum_univ_two,hu,hv]
  simp [sub_eq_add_neg]

theorem wedge_product_bound {q : E →L[ℝ] ℝ} {a : Alt d 1} {T : E → ℝ} {Q A : ℝ}
    (hq : ∀ u, ‖q u‖ ^ 2 ≤ Q * T u) (ha : ∀ u, ‖a ![u]‖ ^ 2 ≤ A * T u) (u v : E) :
    2 * ‖realModelOneWedge q a ![u,v]‖ ≤ (Q + A) * (T u + T v) := by
  rw [wedge_product]
  have he := norm_sub_le (q u * a ![v]) (q v * a ![u])
  rw [norm_mul,norm_mul] at he
  linarith only [he,hq u,hq v,ha u,ha v,
    sq_nonneg (‖q u‖ - ‖a ![v]‖),sq_nonneg (‖q v‖ - ‖a ![u]‖)]

theorem cutoff_estimate_pair {o w e : ℝ} {t B C D : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ho : 2 * ‖o‖ ≤ B) (hw : 2 * ‖w‖ ≤ C) (he : 2 * ‖e‖ ≤ D) :
    2 * ‖o + (w + t * (e - o))‖ ≤ B + C + D := by
  rw [show o + (w + t * (e - o)) = (1-t) * o + (w + t * e) by ring]
  have h₁ : ‖(1-t) * o‖ ≤ ‖o‖ := by
    rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr ht')]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have h₂ : ‖t * e‖ ≤ ‖e‖ := by
    rw [norm_mul, Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_left (norm_nonneg _) ht'
  linarith only [ho,hw,he,h₁,h₂,norm_add_le ((1-t) * o) (w + t * e),norm_add_le w (t * e)]


end Boundary

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
