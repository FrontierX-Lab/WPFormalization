import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryFactor

/-! A quadratic estimate bounds the alternating operator in standard coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

namespace Boundary
open SmoothCurves SmoothCurves.PositiveLevi Matrix
open scoped MatrixOrder ComplexOrder

variable {d : ℕ} {A B : Alt d 2}
local notation "J" => SmoothCurves.rotation d
local notation "X" => RealModel d

def squareBound (d : ℕ) : ℝ := ‖standard d‖ * ‖SmoothCurves.rotation d‖

theorem squareBound_nonneg (d : ℕ) : 0 ≤ squareBound d :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem standard_upper (u : X) : standard d ![u, J u] ≤ squareBound d * ‖u‖ ^ 2 := by
  have h := (standard d).le_opNorm ![u, J u]
  rw [Fin.prod_univ_two] at h
  change _ ≤ ‖standard d‖ * (‖u‖ * ‖J u‖) at h
  refine (le_abs_self _).trans (h.trans ?_)
  calc
    _ ≤ ‖standard d‖ * (‖u‖ * (‖SmoothCurves.rotation d‖ * ‖u‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((SmoothCurves.rotation d).le_opNorm u) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by unfold squareBound; ring

theorem standard_dominates (hb : ∀ u v, 2 * ‖B ![u, v]‖ ≤
    standard d ![u, J u] + standard d ![v, J v]) : ‖B‖ ≤ squareBound d := by
  have hp (u v : X) : ‖bilinear B u v‖ ≤ squareBound d * (‖u‖ * ‖v‖) := by
    by_cases hu : u = 0
    · subst u; simp
    by_cases hv : v = 0
    · subst v; simp
    have h := (hb (‖v‖ • u) (‖u‖ • v)).trans
      (add_le_add (standard_upper _) (standard_upper _))
    change 2 * ‖bilinear B (‖v‖ • u) (‖u‖ • v)‖ ≤ _ at h
    simp only [map_smul,LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _)] at h
    apply le_of_mul_le_mul_left _ (show 0 < 2 * ‖u‖ * ‖v‖ by positivity)
    linarith only [h]
  apply ContinuousAlternatingMap.opNorm_le_bound _ (squareBound_nonneg d)
  intro w
  rw [Fin.prod_univ_two,show w = ![w 0,w 1] by funext i; fin_cases i <;> rfl]
  exact hp _ _

def densityConstant (d : ℕ) : ℝ := (liouville_bound d (squareBound_nonneg d)).choose + 1

theorem densityConstant_pos (d : ℕ) : 0 < densityConstant d :=
  add_pos_of_nonneg_of_pos (liouville_bound d (squareBound_nonneg d)).choose_spec.1 one_pos

theorem densityConstant_nonneg (d : ℕ) : 0 ≤ densityConstant d := (densityConstant_pos d).le

theorem standard_density (hb : ∀ u v, 2 * ‖B ![u, v]‖ ≤
    standard d ![u, J u] + standard d ![v, J v]) : ‖liouville B‖ ≤ densityConstant d :=
  ((liouville_bound d (squareBound_nonneg d)).choose_spec.2 B (standard_dominates hb)).trans
    (le_add_of_nonneg_right zero_le_one)

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
