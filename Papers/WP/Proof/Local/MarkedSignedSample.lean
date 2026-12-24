import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.WP.Proof.Local.MarkedSignedScale
import Papers.WP.Proof.Local.MarkedRankSnake

/-! The sampled label phase uses the same leaf factor as the physical label. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open OrdinarySpatialCylinder

def signedSample (N : ℕ) (t : FiniteTree) (x : I) :=
  signedScale N * (ordinarySpatialCoordinates t).2.2 (index (ordinaryMarkedWordReadout t) x)

def signedPhase {J : Type} [Fintype J] (b : J → ℝ) (x : J → I) (F : I → ℝ) : ℂ :=
  Complex.exp (((∑ j, b j * F (x j) : ℝ) : ℂ) * Complex.I)

theorem signedPhase_eq {J : Type} [Fintype J] (b : J → ℝ) (x : J → I) (N : ℕ)
    (t : FiniteTree) : signedPhase b x (signedSample N t) = rankPhase b x N t := by
  rw [signedPhase,rankPhase,mul_comm _ Complex.I]
  congr 3
  apply Finset.sum_congr rfl
  intro j _
  rw [signedSample,rankWeight,signedScale,Real.rpow_neg (by positivity),
    div_eq_mul_inv (b j),mul_assoc]

theorem signedPhase_norm {J : Type} [Fintype J] (b : J → ℝ) (x : J → I) (F : I → ℝ) :
    ‖signedPhase b x F‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_sub_le (a b : ℝ) :
    ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ≤ |a - b| := by
  have he : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub,mul_one,← Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem signedPhase_bound {J : Type} [Fintype J] (b : J → ℝ) (x : J → I)
    {F G : I → ℝ} {v : ℝ} (h : ∀ y, |F y - G y| ≤ v) :
    ‖signedPhase b x F - signedPhase b x G‖ ≤ (∑ j, |b j|) * v := by
  unfold signedPhase
  refine (phase_sub_le _ _).trans ?_
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
