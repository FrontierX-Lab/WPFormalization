import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakOpen

/-! A single normal derivative pairs with the mixed transgression. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


def flux (Q A : Alt d 2) (η : Alt d 1) (ζ : E →L[ℝ] ℝ) : ℝ := by
  cases d with
  | zero => exact 0
  | succ j =>
    exact (realModelOneWedge ζ (transgress Q A η j))
      (Pi.basisFun ℝ (Fin (2 * j + 1 + 1))) / (j + 1).factorial

theorem flux_succ (Q A : Alt (d + 1) 2) (η : Alt (d + 1) 1)
    (ζ : RealModel (d + 1) →L[ℝ] ℝ) :
    flux Q A η ζ = (realModelOneWedge ζ (transgress Q A η d))
      (Pi.basisFun ℝ (Fin (2 * d + 1 + 1))) / (d + 1).factorial := rfl

theorem flux_smul (Q A : Alt d 2) (η : Alt d 1) (ζ : E →L[ℝ] ℝ) (r : ℝ) :
    flux Q A η (r • ζ) = r * flux Q A η ζ := by
  cases d with
  | zero => simp [flux]
  | succ j =>
    have h : (r • ζ).smulRight (transgress Q A η j) =
        r • ζ.smulRight (transgress Q A η j) := by
      ext v w
      simp [mul_smul]
    rw [flux_succ, flux_succ, realModelOneWedge, realModelOneWedge,
      ← alternatizeUncurryFinCLM_apply, h, ← alternatizeUncurryFinCLM_apply, map_smul,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_div_assoc]

theorem flux_zero (Q A : Alt d 2) (η : Alt d 1) : flux Q A η 0 = 0 := by
  simpa using flux_smul Q A η 0 0

theorem flux_test {χ : RealModel (d + 1) → ℝ} {Q A : RealModel (d + 1) → Alt (d + 1) 2}
    {η : RealModel (d + 1) → Alt (d + 1) 1} (x : RealModel (d + 1)) :
    (tested χ (fun y => transgress (Q y) (A y) (η y) d)
      (fun y => power (Q y + A y) (d + 1) - power (Q y) (d + 1)) x)
        (Pi.basisFun ℝ (Fin (2*d + 1+1))) / (d + 1).factorial =
      flux (Q x) (A x) (η x) (fderiv ℝ χ x) +
        χ x * (liouville (Q x + A x) - liouville (Q x)) := by
  rw [tested, ContinuousAlternatingMap.add_apply, add_div, flux_succ]
  congr 1
  change χ x * ((power (Q x + A x) (d + 1) - power (Q x) (d + 1))
    (Pi.basisFun ℝ (Fin (2 * (d + 1))))) / _ = _
  rw [ContinuousAlternatingMap.sub_apply, mul_div_assoc, sub_div]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
