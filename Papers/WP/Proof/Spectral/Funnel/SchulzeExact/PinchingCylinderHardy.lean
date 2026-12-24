import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sharp quarter lower bound for the radial form of the model cylinder.
The same inequality applies at zero waist, with no boundary term at height zero. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory

namespace WP.V5.Spectral.SchulzeExact

/-- The radial energy controls one quarter of the mass in the period-one
area coordinate. Only the outer interval endpoints carry boundary conditions. -/
theorem pinching_cylinder_radial_hardy (ell a b : ℝ) (hab : a ≤ b)
    (u v : ℝ → ℝ) (hu : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v)
    (ha : u a = 0) (hb : u b = 0) :
    (1 / 4 : ℝ) * (∫ x in a..b, u x ^ 2) ≤
      ∫ x in a..b, (ell ^ 2 + x ^ 2) * v x ^ 2 := by
  have hUC : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  let m (x : ℝ) := u x ^ 2
  let d (x : ℝ) := u x ^ 2 + 2 * x * u x * v x
  let r (x : ℝ) := x ^ 2 * v x ^ 2
  have hM : Continuous m := hUC.pow 2
  have hD : Continuous d :=
    (hUC.pow 2).add ((((continuous_const.mul continuous_id).mul hUC).mul hv))
  have hR : Continuous r := (continuous_id.pow 2).mul (hv.pow 2)
  have hDeriv (x : ℝ) : HasDerivAt (fun x => x * u x ^ 2) (d x) x := by
    have hRaw := (hasDerivAt_id x).mul ((hu x).pow 2)
    change HasDerivAt (fun t : ℝ => t * u t ^ 2)
      (1 * u x ^ 2 + x * (((2 : ℕ) : ℝ) * u x ^ (2 - 1) * v x)) x at hRaw
    have he : 1 * u x ^ 2 + x * (((2 : ℕ) : ℝ) * u x ^ (2 - 1) * v x) = d x := by
      norm_num [d] <;> ring
    exact he ▸ hRaw
  have hFTC : (∫ x in a..b, d x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDeriv x)
      (hD.intervalIntegrable a b),ha,hb]
    ring
  have hSquare : 0 ≤ ∫ x in a..b, (x * v x + u x / 2) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have hExpand :
      (∫ x in a..b, (x * v x + u x / 2) ^ 2) =
      (∫ x in a..b, r x + (1 / 2 : ℝ) * d x - (1 / 4 : ℝ) * m x) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [r,d,m]
    ring
  have hSum : Continuous (fun x : ℝ => r x + (1 / 2 : ℝ) * d x) :=
    hR.add (hD.const_mul _)
  have hMassInt : IntervalIntegrable (fun x : ℝ => (1 / 4 : ℝ) * m x) volume a b :=
    (hM.const_mul _).intervalIntegrable a b
  have hDInt : IntervalIntegrable (fun x : ℝ => (1 / 2 : ℝ) * d x) volume a b :=
    (hD.const_mul _).intervalIntegrable a b
  have hIntegral :
      (∫ x in a..b, r x + (1 / 2 : ℝ) * d x - (1 / 4 : ℝ) * m x) =
      (∫ x in a..b, r x) - (1 / 4 : ℝ) * ∫ x in a..b, m x := by
    calc
      _ = (∫ x in a..b, r x + (1 / 2 : ℝ) * d x) - (∫ x in a..b, (1 / 4 : ℝ) * m x) :=
        intervalIntegral.integral_sub (hSum.intervalIntegrable a b) hMassInt
      _ = _ := by
        rw [intervalIntegral.integral_add (hR.intervalIntegrable a b) hDInt,
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hFTC]
        ring
  rw [hExpand,hIntegral] at hSquare
  have hMetric : Continuous (fun x : ℝ => (ell ^ 2 + x ^ 2) * v x ^ 2) :=
    (continuous_const.add (continuous_id.pow 2)).mul (hv.pow 2)
  calc
    _ ≤ ∫ x in a..b, r x := by change (1 / 4 : ℝ) * (∫ x in a..b, m x) ≤ _; linarith only [hSquare]
    _ ≤ _ := intervalIntegral.integral_mono_on hab (hR.intervalIntegrable a b)
      (hMetric.intervalIntegrable a b) fun x _ =>
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg ell)) (sq_nonneg (v x))

end WP.V5.Spectral.SchulzeExact
