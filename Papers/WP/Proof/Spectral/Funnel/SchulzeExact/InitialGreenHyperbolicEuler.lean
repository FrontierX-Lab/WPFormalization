import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalGreenHyperbolicTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.InitialEulerProduct

/-! The genuine geometric hyperbolic Green term on the initial line
equals the corresponding exact original Euler logarithmic derivative. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane NNReal ENNReal
open WP.Geometry.HyperbolicModel WP.Geometry.ActualOrientedPrimitive
open WP.V5.Spectral.ModelZeta

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- The total physical contribution of the genuine hyperbolic deck
terms in the original Green diagonal. -/
def actualHyperbolicGreenMass (s : ℝ≥0) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in OrbitSurface.fundamentalDomain (sourceGroup s),
    ∑' a : {g : sourceGroup s // 2 < |Matrix.trace (g : SL(2,ℝ)).val|},
      ENNReal.ofReal (freeHyperbolicGreenProfile (r : ℂ) (dist z (a.val • z))).re

/-- The actual initial geometric hyperbolic trace is finite and its
spectral multiplier gives the exact initial Euler logarithmic derivative. -/
theorem actual_initial_euler_logDeriv_eq_hyperbolic_green_mass (s : ℝ≥0) (r : ℝ) (hr : 1 < r) :
    actualHyperbolicGreenMass s r ≠ ∞ ∧
      logDeriv (actualEulerProduct s) (r : ℂ) =
        (((2*r-1) * (actualHyperbolicGreenMass s r).toReal : ℝ) : ℂ) := by
  let Γ := sourceGroup s
  let P := Primitive Γ × ℕ
  let L (p : P) := length Γ p.1
  let v (p : P) := ((p.2 + 1 : ℕ) : ℝ) * L p
  let W (p : P) := L p * Real.exp (-(r-1/2)*v p) / ((2*r-1) * (2 * Real.sinh (v p/2)))
  let E (p : P) := L p * Real.exp (-r*v p) / (1 - Real.exp (-v p))
  let t (p : P) := initialPrimitiveRepetitionTerm s (r : ℂ) (forget Γ p.1,p.2)
  have hp (p : P) : 0 < L p := length_pos Γ p.1
  have hv (p : P) : 0 < v p := mul_pos (by positivity) (hp p)
  have hD (p : P) : 0 < 1 - Real.exp (-v p) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hv p)))
  have hEn (p : P) : 0 ≤ E p :=
    div_nonneg (mul_nonneg (hp p).le (Real.exp_pos _).le) (hD p).le
  have hScale (p : P) : (2*r-1) * W p = E p :=
    green_abel_orbital_euler_weight r (L p) (v p) hr (hv p)
  have hT (p : P) : t p = (E p : ℂ) := by
    unfold t E v L initialPrimitiveRepetitionTerm
    simp only [WP.Geometry.ActualOrientedPrimitive.length,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_natCast]
    congr 1
    · congr 1
      congr 1
      ring
  have hAbs := actual_initial_oriented_repetition_absolute s (r : ℂ) hr
  have hEs : Summable E := by
    change Summable (fun p : P => ‖t p‖) at hAbs
    simpa only [hT,Complex.norm_real,Real.norm_of_nonneg (hEn _)] using hAbs
  have hS : 0 < 2*r-1 := by linarith
  have hW (p : P) : W p = E p / (2*r-1) := by
    apply (eq_div_iff hS.ne').mpr
    rw [mul_comm,hScale]
  have hWs : Summable W := by
    change Summable (fun p => W p)
    simp_rw [hW]
    exact hEs.div_const (2*r-1)
  have hWn (p : P) : 0 ≤ W p := by rw [hW]; exact div_nonneg (hEn p) hS.le
  have hMass : actualHyperbolicGreenMass s r = ENNReal.ofReal (∑' p : P, W p) := by
    calc
      actualHyperbolicGreenMass s r = ∑' p : P, ENNReal.ofReal (W p) :=
        actual_hyperbolic_green_trace_lintegral (sourceGroup s) r hr
      _ = _ := (ENNReal.ofReal_tsum_of_nonneg hWn hWs).symm
  refine ⟨by rw [hMass]; exact ENNReal.ofReal_ne_top,?_⟩
  rw [actual_initial_euler_logDeriv_eq_oriented_repetitions s (r : ℂ) hr,hMass,
    ENNReal.toReal_ofReal (tsum_nonneg hWn)]
  change (∑' p : P, t p) = _
  simp_rw [hT]
  rw [← Complex.ofReal_tsum E]
  congr 1
  rw [← tsum_mul_left]
  exact tsum_congr (fun p => (hScale p).symm)

/-- The prescribed short Euler factor is subtracted from the literal
original hyperbolic Green logarithmic derivative. -/
theorem actual_initial_normalized_logDeriv_eq_hyperbolic_green_mass (s : ℝ≥0) (r : ℝ)
    (hr : 1 < r) :
    logDeriv (fun z => actualEulerProduct s z / sourceEdgeFactor s z) (r : ℂ) =
      (((2*r-1) * (actualHyperbolicGreenMass s r).toReal : ℝ) : ℂ) -
        logDeriv (sourceEdgeFactor s) (r : ℂ) := by
  rw [actual_initial_normalized_logDeriv_eq_oriented_repetitions s (r : ℂ) hr,
    ← actual_initial_euler_logDeriv_eq_oriented_repetitions s (r : ℂ) hr,
    (actual_initial_euler_logDeriv_eq_hyperbolic_green_mass s r hr).2]

end WP.V5.Spectral.SchulzeExact
