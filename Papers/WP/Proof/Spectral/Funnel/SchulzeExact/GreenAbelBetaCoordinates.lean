import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two monotonic branches that turn the free Green Beta integral
into its ordinary Abel integral. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.V5.Spectral.SchulzeExact

/-- The radial displacement at a hyperbolic distance with parameter
`a = exp (-r)`. -/
def greenAbelDisplacement (a : ℝ) : ℝ := (1 - a) ^ 2 / a

/-- The quadratic Beta-to-Abel coordinate on the unit interval. -/
def greenAbelBetaCoordinate (a x : ℝ) : ℝ :=
  4 * x * (1 - x) / (a * (4 * x + greenAbelDisplacement a))

private theorem greenAbelDisplacement_pos {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    0 < greenAbelDisplacement a := by
  unfold greenAbelDisplacement
  exact div_pos (pow_pos (sub_pos.mpr ha') _) ha

private theorem greenAbelBetaDen_pos {a x : ℝ} (ha : 0 < a) (ha' : a < 1) (hx : 0 ≤ x) :
    0 < 4 * x + greenAbelDisplacement a := by
  linarith [greenAbelDisplacement_pos ha ha']

/-- The two turning points and the exact normalized height at the
interior maximum. -/
theorem green_abel_beta_coordinate_endpoints (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    greenAbelBetaCoordinate a 0 = 0 ∧
      greenAbelBetaCoordinate a ((1 - a) / 2) = 1 ∧
      greenAbelBetaCoordinate a 1 = 0 := by
  constructor
  · simp [greenAbelBetaCoordinate]
  constructor
  · have hx : 0 ≤ (1 - a) / 2 := (half_pos (sub_pos.mpr ha')).le
    have hd := greenAbelBetaDen_pos ha ha' hx
    apply (div_eq_iff (mul_ne_zero ha.ne' hd.ne')).mpr
    unfold greenAbelDisplacement
    field_simp [ha.ne']
    ring
  · simp [greenAbelBetaCoordinate]

/-- The Beta-to-Abel Jacobian. Its sign changes at the interior
maximum, while the denominator is positive throughout the interval. -/
theorem green_abel_beta_coordinate_hasDerivAt (a x : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hx : 0 ≤ x) :
    HasDerivAt (greenAbelBetaCoordinate a)
      (4 / (a * (4 * x + greenAbelDisplacement a)) *
        (1 - a * greenAbelBetaCoordinate a x - 2 * x)) x := by
  let t := greenAbelDisplacement a
  have hd : 0 < 4 * x + t := greenAbelBetaDen_pos ha ha' hx
  have hX : HasDerivAt (fun q : ℝ => q) 1 x := hasDerivAt_id x
  have hOne : HasDerivAt (fun q : ℝ => 1 - q) (-1) x := by
    simpa only [sub_eq_add_neg,Pi.neg_apply] using hX.neg.const_add 1
  have hNum := (hX.mul hOne).const_mul 4
  have hDen := ((hX.const_mul 4).add_const t).const_mul a
  have h := hNum.div hDen (mul_ne_zero ha.ne' hd.ne')
  convert h using 1
  · funext q
    simp only [greenAbelBetaCoordinate,Pi.div_apply,Pi.mul_apply,t,mul_assoc]
  · change 4 / (a * (4 * x + t)) * (1 - a * (4 * x * (1 - x) / (a * (4 * x + t))) - 2 * x) = _
    simp only [Pi.mul_apply]
    field_simp [ha.ne',hd.ne']
    ring

/-- The exact Jacobian numerator is the signed square root of the
Abel discriminant. -/
theorem green_abel_beta_discriminant (a x : ℝ) (ha : 0 < a) (ha' : a < 1) (hx : 0 ≤ x) :
    (1 - greenAbelBetaCoordinate a x) * (1 - a ^ 2 * greenAbelBetaCoordinate a x) =
      (1 - a * greenAbelBetaCoordinate a x - 2 * x) ^ 2 := by
  let t := greenAbelDisplacement a
  let y := greenAbelBetaCoordinate a x
  have hd : 0 < 4 * x + t := greenAbelBetaDen_pos ha ha' hx
  have hAt : a * t = (1 - a) ^ 2 := by
    dsimp only [t,greenAbelDisplacement]
    field_simp [ha.ne']
  have hY : a * (4 * x + t) * y = 4 * x * (1 - x) := by
    unfold y greenAbelBetaCoordinate
    change a * (4 * x + t) * (4 * x * (1 - x) / (a * (4 * x + t))) = _
    exact mul_div_cancel₀ _ (mul_ne_zero ha.ne' hd.ne')
  change (1 - y) * (1 - a ^ 2 * y) = (1 - a * y - 2 * x) ^ 2
  linear_combination -hY + y * hAt

/-- The discriminant root has a fixed sign on either side of the
turning point, by its exact linear factorization. -/
theorem green_abel_beta_jacobian_factor (a x : ℝ) (ha : 0 < a) (ha' : a < 1) (hx : 0 ≤ x) :
    1 - a * greenAbelBetaCoordinate a x - 2 * x =
      (4 * (((1 - a) / 2) - x) * (x + (1 - a) / (2 * a))) /
        (4 * x + greenAbelDisplacement a) := by
  let t := greenAbelDisplacement a
  let y := greenAbelBetaCoordinate a x
  have hd : 0 < 4 * x + t := greenAbelBetaDen_pos ha ha' hx
  have hAt : a * t = (1 - a) ^ 2 := by
    dsimp only [t,greenAbelDisplacement]
    field_simp [ha.ne']
  have hY : a * (4 * x + t) * y = 4 * x * (1 - x) := by
    unfold y greenAbelBetaCoordinate
    change a * (4 * x + t) * (4 * x * (1 - x) / (a * (4 * x + t))) = _
    exact mul_div_cancel₀ _ (mul_ne_zero ha.ne' hd.ne')
  change 1 - a * y - 2 * x = (4 * (((1 - a) / 2) - x) * (x + (1 - a) / (2 * a))) / (4 * x + t)
  apply (eq_div_iff hd.ne').mpr
  apply mul_left_cancel₀ ha.ne'
  calc
    _ = (1 - 2*x) * (4*a*x + (1-a)^2) - a * (4*x*(1-x)) := by
      linear_combination -a * hY + (1 - 2*x) * hAt
    _ = _ := by field_simp [ha.ne']; ring

end WP.V5.Spectral.SchulzeExact
