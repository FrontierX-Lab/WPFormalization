import Mathlib

/-! The pointwise radial conjugation for the physical funnel metric. -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.FunnelModes

private def halfLogDensityDerivative (r : ℝ) : ℝ :=
  Real.sinh r / (2 * Real.cosh r)

private theorem hasDerivAt_halfLogDensityDerivative (r : ℝ) :
    HasDerivAt halfLogDensityDerivative (1 / (2 * Real.cosh r ^ 2)) r := by
  have hc := (Real.cosh_pos r).ne'
  have hd := (Real.hasDerivAt_sinh r).div ((Real.hasDerivAt_cosh r).const_mul 2)
    (mul_ne_zero (by norm_num) hc)
  have hnum : Real.cosh r * (2 * Real.cosh r) - Real.sinh r * (2 * Real.sinh r) = 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq r]
  rw [hnum] at hd
  convert hd using 1
  · rfl
  · rw [mul_pow]
    field_simp [hc]

private theorem hasDerivAt_sqrt_density (s : ℝ) (hs : 0 < s) (r : ℝ) :
    HasDerivAt (fun x => Real.sqrt (s * Real.cosh x))
      (halfLogDensityDerivative r * Real.sqrt (s * Real.cosh r)) r := by
  have hc := Real.cosh_pos r
  have hρ : 0 < s * Real.cosh r := mul_pos hs hc
  have hd := ((Real.hasDerivAt_cosh r).const_mul s).sqrt hρ.ne'
  convert hd using 1
  unfold halfLogDensityDerivative
  set w := Real.sqrt (s * Real.cosh r) with hw
  have hne : w ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  have hsq : w ^ 2 = s * Real.cosh r := Real.sq_sqrt hρ.le
  have hgen : s = w ^ 2 / Real.cosh r := (eq_div_iff hc.ne').2 hsq.symm
  change Real.sinh r / (2 * Real.cosh r) * w = s * Real.sinh r / (2 * w)
  rw [hgen]
  field_simp [hc.ne', hne]

private theorem sqrt_density_second_factor (r : ℝ) :
    1 / (2 * Real.cosh r ^ 2) + halfLogDensityDerivative r ^ 2 =
      1 / 4 + 1 / (4 * Real.cosh r ^ 2) := by
  unfold halfLogDensityDerivative
  field_simp [(Real.cosh_pos r).ne']
  nlinarith [Real.cosh_sq_sub_sinh_sq r]

/-- The physical radial operator at period one, conjugated by the square
root of the funnel area density. The potential is exactly that of (K.13). -/
theorem radial_funnel_conjugation (s k : ℝ) (hs : 0 < s) (m : ℤ)
    (u : ℝ → ℂ) (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u)) (r : ℝ) :
    let w := fun x : ℝ => Real.sqrt (s * Real.cosh x);
    let v := fun x : ℝ => w x • u x;
    (-deriv (deriv v) r) +
        (k ^ 2 + (1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s ^ 2) /
          Real.cosh r ^ 2) • v r =
      w r • (-deriv (deriv u) r - (Real.sinh r / Real.cosh r) • deriv u r +
        (4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / (s * Real.cosh r) ^ 2 - (1 / 4 - k ^ 2)) • u r) := by
  dsimp only
  let w := fun x : ℝ => Real.sqrt (s * Real.cosh x)
  let v := fun x : ℝ => w x • u x
  let q := halfLogDensityDerivative
  have hW (x : ℝ) : HasDerivAt w (q x * w x) x := hasDerivAt_sqrt_density s hs x
  have hV : deriv v = fun x => w x • deriv u x + (q x * w x) • u x := by
    funext x
    exact ((hW x).smul (hu x).hasDerivAt).deriv
  have hV2 : deriv (deriv v) r =
      w r • deriv (deriv u) r + (q r * w r) • deriv u r +
        ((q r * w r) • deriv u r +
          (1 / (2 * Real.cosh r ^ 2) * w r + q r * (q r * w r)) • u r) := by
    rw [hV]
    exact (((hW r).smul (hdu r).hasDerivAt).add
      (((hasDerivAt_halfLogDensityDerivative r).mul (hW r)).smul (hu r).hasDerivAt)).deriv
  change -deriv (deriv v) r + _ • v r = w r • _
  rw [hV2]
  have hQ : (Real.sinh r / Real.cosh r) = 2 * q r := by
    change _ = 2 * (Real.sinh r / (2 * Real.cosh r))
    ring
  have hA : 1 / (2 * Real.cosh r ^ 2) * w r + q r * (q r * w r) =
      (1 / 4 + 1 / (4 * Real.cosh r ^ 2)) * w r := by
    rw [← sqrt_density_second_factor r]
    change _ = (1 / (2 * Real.cosh r ^ 2) + q r ^ 2) * w r
    ring
  have hB : 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / (s * Real.cosh r) ^ 2 =
      (4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s ^ 2) / Real.cosh r ^ 2 := by
    rw [mul_pow, div_div]
  rw [hA, hB, hQ]
  dsimp only [v]
  module

end WP.V5.Spectral.FunnelModes
