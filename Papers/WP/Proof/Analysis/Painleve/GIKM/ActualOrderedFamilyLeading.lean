import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualOrderedLaplaceLeading
import Papers.WP.Proof.Analysis.Painleve.GIKM.AdjacentPIIdentification

/-! The actual ordered family inherits its signed symbolic leading jump in
original PI coordinates. Identification with the numerical -S₁ stays open. -/
noncomputable section
namespace WP.Analysis.PainleveOrderedJumpActual
open Set Filter Complex PainleveNativeActual PainleveGIKMActual PainleveAdjacentActual
open WP.External.PainleveAnalytic hiding action
open scoped Topology
local notation "A" => PainleveNativeActual.action

/-- The original native-to-PI factor changes the leading constant by sqrt A. -/
def piStokesMultiplier : ℂ := nativeStokesMultiplier / (Real.sqrt A : ℂ)

lemma piStokesMultiplier_ne_zero : piStokesMultiplier ≠ 0 :=
  div_ne_zero nativeStokesMultiplier_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr PainleveNativeActual.action_pos).ne')

lemma coordinate_ofReal (x : ℝ) (hx : 0 < x) :
    coordinate (x : ℂ) = (Real.rpow (x / A) (4 / 5) : ℂ) := by
  simpa only [ray, Complex.ofReal_zero, mul_zero, zero_mul, zero_div, exp_zero, mul_one] using
    coordinate_ray x 0 hx (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

lemma fifthRoot_ofReal_sq (x : ℝ) (hx : 0 < x) :
    fifthRoot (x : ℂ) ^ 2 = (Real.rpow (x / A) (2 / 5) : ℂ) := by
  simpa only [ray, Complex.ofReal_zero, mul_zero, zero_mul, exp_zero, mul_one,
    polarPower, Nat.cast_ofNat] using
    fifthRoot_ray_pow x 0 hx (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) 2

lemma original_action_coordinate (Z : ℝ) (hZ : 0 < Z) :
    coordinate ((A * Real.rpow Z (5 / 4) : ℝ) : ℂ) = (Z : ℂ) ∧
      fifthRoot ((A * Real.rpow Z (5 / 4) : ℝ) : ℂ) ^ 2 = (Real.sqrt Z : ℂ) := by
  have hx : 0 < A * Real.rpow Z (5 / 4) :=
    mul_pos PainleveNativeActual.action_pos (Real.rpow_pos_of_pos hZ _)
  have ha : A * Real.rpow Z (5 / 4) / A = Real.rpow Z (5 / 4) := by
    field_simp [PainleveNativeActual.action_pos.ne']
  rw [coordinate_ofReal _ hx, fifthRoot_ofReal_sq _ hx, ha]
  simp only [Real.rpow_eq_pow]
  constructor
  · rw [← Real.rpow_mul hZ.le]
    norm_num
  · rw [← Real.rpow_mul hZ.le]
    norm_num [Real.sqrt_eq_rpow]

lemma symbolic_PI_native_scale (Z : ℝ) (hZ : 0 < Z) :
    (Real.sqrt Z : ℂ) *
      (nativeStokesMultiplier * exp (-((A * Real.rpow Z (5 / 4) : ℝ) : ℂ)) *
        (Real.rpow (A * Real.rpow Z (5 / 4)) (-1 / 2) : ℂ)) =
    piStokesMultiplier * exp (-((A * Real.rpow Z (5 / 4) : ℝ) : ℂ)) *
      (Real.rpow Z (-1 / 8) : ℂ) := by
  have hs : Real.sqrt Z * Real.rpow (A * Real.rpow Z (5 / 4)) (-1 / 2) =
      Real.rpow Z (-1 / 8) / Real.sqrt A := by
    simp only [Real.sqrt_eq_rpow, Real.rpow_eq_pow]
    rw [Real.mul_rpow PainleveNativeActual.action_pos.le (Real.rpow_nonneg hZ.le _),
      ← Real.rpow_mul hZ.le,
      show (5 / 4 : ℝ) * (-1 / 2) = -(5 / 8) by norm_num,
      show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
      Real.rpow_neg PainleveNativeActual.action_pos.le]
    calc
      _ = (Z ^ (1 / 2 : ℝ) * Z ^ (-(5 / 8) : ℝ)) / A ^ (1 / 2 : ℝ) := by ring
      _ = _ := by rw [← Real.rpow_add hZ]; norm_num
  have hc : (Real.sqrt Z : ℂ) *
      (Real.rpow (A * Real.rpow Z (5 / 4)) (-1 / 2) : ℂ) =
      (Real.rpow Z (-1 / 8) : ℂ) / (Real.sqrt A : ℂ) := by exact_mod_cast hs
  unfold piStokesMultiplier
  calc
    _ = nativeStokesMultiplier * exp (-((A * Real.rpow Z (5 / 4) : ℝ) : ℂ)) *
        ((Real.sqrt Z : ℂ) *
          (Real.rpow (A * Real.rpow Z (5 / 4)) (-1 / 2) : ℂ)) := by ring
    _ = _ := by rw [hc]; ring

/-- Original A, exponent and power, with the actual signed symbolic
connection coefficient. This is not the numerical GIKM fixed_leading_jump field. -/
theorem ordered_family_leading_symbolic :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ Z : ℝ, R ≤ Z →
      ‖(family 1 (Z : ℂ) - family 0 (Z : ℂ)) /
        (piStokesMultiplier * exp (-((A * Real.rpow Z (5 / 4) : ℝ) : ℂ)) *
          (Real.rpow Z (-1 / 8) : ℂ)) - 1‖ ≤ C * Real.rpow Z (-5 / 4) := by
  have hφ : 0 < Real.pi / 4 := by positivity
  have hφπ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨C, R, hC, _, hlead⟩ := actual_ordered_leading_relative (Real.pi / 4) hφ hφπ
  obtain ⟨T, _, hordered⟩ := ordered_family_difference_laplace (Real.pi / 4) hφ hφπ
  have hlarge : Tendsto (fun Z : ℝ => A * Real.rpow Z (5 / 4)) atTop atTop := by
    simpa only [Real.rpow_eq_pow] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 4)).const_mul_atTop
        PainleveNativeActual.action_pos
  obtain ⟨U, hU⟩ := eventually_atTop.mp ((tendsto_atTop.mp hlarge) (max R T))
  refine ⟨C / A, max U 1, div_pos hC PainleveNativeActual.action_pos,
    lt_max_of_lt_right zero_lt_one, ?_⟩
  intro Z hZ
  have hZpos : 0 < Z := zero_lt_one.trans_le ((le_max_right U 1).trans hZ)
  have hx := hU Z ((le_max_left U 1).trans hZ)
  have hxR := (le_max_left R T).trans hx
  have hxT := (le_max_right R T).trans hx
  have he := hordered (A * Real.rpow Z (5 / 4)) hxT
  rw [(original_action_coordinate Z hZpos).1, (original_action_coordinate Z hZpos).2] at he
  change family 1 (Z : ℂ) - family 0 (Z : ℂ) =
    (Real.sqrt Z : ℂ) * orderedLaplaceJump (Real.pi / 4) (A * Real.rpow Z (5 / 4)) at he
  rw [he, ← symbolic_PI_native_scale Z hZpos, mul_div_mul_left _ _
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hZpos).ne')]
  apply (hlead _ hxR).trans_eq
  simp only [Real.rpow_eq_pow]
  rw [show (-5 / 4 : ℝ) = -(5 / 4) by ring, Real.rpow_neg hZpos.le]
  ring

end WP.Analysis.PainleveOrderedJumpActual
