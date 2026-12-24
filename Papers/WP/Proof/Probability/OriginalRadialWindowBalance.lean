import Papers.WP.Proof.Probability.OriginalPinnedRadialPrefix

/-! Detailed balance of the actual radial transition and the exact
printed window coefficient left by reversing the right observation. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace WP.Probability.Wiener

/-- Dividing the actual radial transition by its terminal squared height
makes its two physical endpoints symmetric. -/
theorem radialEndpointCoefficient_comm (T : ℝ≥0) (x y : ℝ) :
    radialEndpointCoefficient T x y = radialEndpointCoefficient T y x := by
  unfold radialEndpointCoefficient gaussianPDFReal
  rw [show (y-x)^2 = (x-y)^2 by ring,
    show (y-(-x))^2 = (x-(-y))^2 by ring,mul_comm x y]

/-- The exact positive radial heat density before its time reversal. -/
def radialTransitionDensity (T : ℝ≥0) (x y : ℝ) : ℝ :=
  y^2*radialEndpointCoefficient T x y

/-- Detailed balance against squared height, on the exact density of
the positive three-coordinate radial transition. -/
theorem radialTransitionDensity_detailedBalance (T : ℝ≥0) (x y : ℝ) :
    x^2 * radialTransitionDensity T x y = y^2 * radialTransitionDensity T y x := by
  unfold radialTransitionDensity
  rw [radialEndpointCoefficient_comm T y x]
  ring

/-- The coefficient from the radial transition and the pinning endpoint
is literally the printed finite two-window coefficient. -/
theorem radialEndpointCoefficient_div_pinningHeat_eq_windowFactor
    (T s : ℝ≥0) (hT : 0 < T) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    radialEndpointCoefficient s x y / (radialPinningHeat T 0).toReal =
      Real.sqrt (2*Real.pi*(T:ℝ)^3)/(2*x*y) *
        (gaussianPDFReal x s y-gaussianPDFReal (-x) s y) := by
  have hTreal : 0 < (T:ℝ) := by exact_mod_cast hT
  have hSqrt : 0 < Real.sqrt (2*Real.pi*(T:ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hRad : Real.sqrt (2*Real.pi*(T:ℝ)^3) =
      Real.sqrt (2*Real.pi*(T:ℝ))*(T:ℝ) := by
    have hArg : 2*Real.pi*(T:ℝ)^3 = (2*Real.pi*(T:ℝ))*(T:ℝ)^2 := by ring
    rw [hArg,Real.sqrt_mul (by positivity),Real.sqrt_sq hTreal.le]
  have hHeat : (radialPinningHeat T 0).toReal = (2/(T:ℝ))*(Real.sqrt (2*Real.pi*(T:ℝ)))⁻¹ := by
    unfold radialPinningHeat gaussianPDFReal
    rw [ENNReal.toReal_ofReal (by positivity)]
    simp
  rw [hHeat,hRad]
  unfold radialEndpointCoefficient
  field_simp [hTreal.ne',hSqrt.ne',hx.ne',hy.ne']
  <;> ring


/-- Detailed balance along any complete finite observation grid.
The squared endpoint factor telescopes without intermediate divisions. -/
theorem radialTransitionDensity_grid_detailedBalance
    (n : ℕ) (τ : Fin n → ℝ≥0) (y : Fin (n+1) → ℝ) :
    (y 0)^2 * (∏ i : Fin n, radialTransitionDensity (τ i) (y i.castSucc) (y i.succ)) =
      (y (Fin.last n))^2 * (∏ i : Fin n, radialTransitionDensity (τ i) (y i.succ) (y i.castSucc)) := by
  let f (i : Fin (n+1)) := (y i)^2
  let g (i : Fin n) := radialEndpointCoefficient (τ i) (y i.castSucc) (y i.succ)
  change f 0 * (∏ i : Fin n, radialTransitionDensity (τ i) (y i.castSucc) (y i.succ)) =
    f (Fin.last n) * (∏ i : Fin n, radialTransitionDensity (τ i) (y i.succ) (y i.castSucc))
  have hF (i : Fin n) :
      radialTransitionDensity (τ i) (y i.castSucc) (y i.succ) = f i.succ * g i := rfl
  have hR (i : Fin n) :
      radialTransitionDensity (τ i) (y i.succ) (y i.castSucc) = f i.castSucc * g i := by
    unfold radialTransitionDensity f g
    rw [radialEndpointCoefficient_comm (τ i) (y i.succ) (y i.castSucc)]
  simp_rw [hF,hR,Finset.prod_mul_distrib,← mul_assoc]
  rw [← Fin.prod_univ_succ f, mul_comm (f (Fin.last n)) (∏ i : Fin n, f i.castSucc),
    ← Fin.prod_univ_castSucc f]

end WP.Probability.Wiener
