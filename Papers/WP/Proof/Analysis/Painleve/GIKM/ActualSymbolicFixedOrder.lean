import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualJumpCoefficientMatch
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualOrderedFamilyLeading

/-! The actual ordered PI jump has the complete original fixed-order
expansion, with its proved symbolic multiplier. The numerical Stokes
identification is a separate remaining obligation. -/
noncomputable section
namespace WP.Analysis.PainleveOrderedJumpActual
open Set Filter Complex PainleveNativeActual PainleveGIKMActual PainleveAdjacentActual
open WP.External.PainleveAnalytic hiding action
open WP.HigherOrder
open scoped Topology
local notation "A" => PainleveNativeActual.action

/-- Original PI normalization of the canonical rational one-instanton table. -/
def actualSymbolicBCoefficient (n : ℕ) : ℝ := (jumpCoefficient n : ℝ) / A ^ n

lemma actualSymbolicBCoefficient_zero : actualSymbolicBCoefficient 0 = 1 := by
  simp [actualSymbolicBCoefficient, jumpCoefficient_zero]

lemma actualSymbolicBCoefficient_scaled (n : ℕ) :
    A ^ n * actualSymbolicBCoefficient n = (jumpCoefficient n : ℝ) := by
  unfold actualSymbolicBCoefficient
  field_simp [PainleveNativeActual.action_pos.ne']

/-- Exactly the original GIKM recurrence, proved from the canonical jump
recurrence rather than added as coefficient-matching data. -/
theorem actualSymbolicBCoefficient_recursion (n : ℕ) :
    actualSymbolicBCoefficient (n + 1) =
      (8 / (25 * A * ((n + 1 : ℕ) : ℝ))) *
      (12 * (∑ l ∈ Finset.range n, actualSymbolicBCoefficient l *
        (if (n + 2 - l) % 2 = 0 then (zeroInstantonCoefficient ((n + 2 - l) / 2) : ℝ)
          else 0)) - (25 / 64 : ℝ) * (2 * (n : ℝ) + 1) ^ 2 * actualSymbolicBCoefficient n) := by
  have hA : A ≠ 0 := PainleveNativeActual.action_pos.ne'
  have hsum :
      (∑ g ∈ Finset.Icc 2 ((n + 2) / 2), (zeroInstantonCoefficient g : ℝ) *
        A ^ (2 * g) * (jumpCoefficient (n + 2 - 2 * g) : ℝ)) =
      (192 / 25 : ℝ) * A ^ n *
        (∑ g ∈ Finset.Icc 2 ((n + 2) / 2), actualSymbolicBCoefficient (n + 2 - 2 * g) *
          (zeroInstantonCoefficient g : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    have hn := (Finset.mem_Icc.mp hg).2
    have hi : 2 * g + (n + 2 - 2 * g) = n + 2 := by omega
    rw [← actualSymbolicBCoefficient_scaled (n + 2 - 2 * g)]
    calc
      _ = (zeroInstantonCoefficient g : ℝ) * A ^ (n + 2) *
          actualSymbolicBCoefficient (n + 2 - 2 * g) := by
        have hp : A ^ (2 * g) * A ^ (n + 2 - 2 * g) = A ^ (n + 2) := by
          rw [← pow_add, hi]
        linear_combination (zeroInstantonCoefficient g : ℝ) *
          actualSymbolicBCoefficient (n + 2 - 2 * g) * hp
      _ = _ := by rw [pow_add, show A ^ 2 = (192 / 25 : ℝ) from painleveAction_sq]; ring
  have hh := jumpCoefficient_real_scaled_recursion n
  change 2 * ((n + 1 : ℕ) : ℝ) * (jumpCoefficient (n + 1) : ℝ) =
    (∑ g ∈ Finset.Icc 2 ((n + 2) / 2), (zeroInstantonCoefficient g : ℝ) * A ^ (2 * g) *
      (jumpCoefficient (n + 2 - 2 * g) : ℝ)) -
      ((n : ℝ) * (n + 1) + 1 / 4) * (jumpCoefficient n : ℝ) at hh
  rw [hsum, ← actualSymbolicBCoefficient_scaled (n + 1),
    ← actualSymbolicBCoefficient_scaled n, pow_succ] at hh
  rw [instanton_half_index_sum (fun g => (zeroInstantonCoefficient g : ℝ))
    actualSymbolicBCoefficient n, div_mul_eq_mul_div]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num : (25 : ℝ) ≠ 0) hA) hn)).mpr
  have hh' := (mul_left_cancel₀ (pow_ne_zero n hA))
    (show A ^ n * (2 * ((n + 1 : ℕ) : ℝ) * A * actualSymbolicBCoefficient (n + 1)) =
      A ^ n * ((192 / 25 : ℝ) *
        (∑ g ∈ Finset.Icc 2 ((n + 2) / 2), actualSymbolicBCoefficient (n + 2 - 2 * g) *
          (zeroInstantonCoefficient g : ℝ)) -
        ((n : ℝ) * (n + 1) + 1 / 4) * actualSymbolicBCoefficient n) by
      linear_combination hh)
  push_cast at hh' ⊢
  linear_combination (25 / 2 : ℝ) * hh'

lemma original_action_inverse_power (Z : ℝ) (hZ : 0 < Z) (j : ℕ) :
    1 / (A * Real.rpow Z (5 / 4)) ^ j =
      (1 / A ^ j) * Real.rpow Z (-5 * (j : ℝ) / 4) := by
  simp only [Real.rpow_eq_pow]
  rw [show -5 * (j : ℝ) / 4 = -((5 / 4 : ℝ) * j) by ring,
    Real.rpow_neg hZ.le, Real.rpow_mul hZ.le, Real.rpow_natCast, mul_pow]
  ring

lemma normalizedJump_original_family (Z : ℝ) (hZ : 0 < Z) (φ : ℝ)
    (he : family 1 (Z : ℂ) - family 0 (Z : ℂ) =
      (Real.sqrt Z : ℂ) * orderedLaplaceJump φ (A * Real.rpow Z (5 / 4))) :
    (family 1 (Z : ℂ) - family 0 (Z : ℂ)) /
      (piStokesMultiplier * exp (-((A * Real.rpow Z (5 / 4) : ℝ) : ℂ)) *
        (Real.rpow Z (-1 / 8) : ℂ)) = nativeNormalizedJump φ (A * Real.rpow Z (5 / 4)) := by
  have hx : 0 < A * Real.rpow Z (5 / 4) :=
    mul_pos PainleveNativeActual.action_pos (Real.rpow_pos_of_pos hZ _)
  rw [he, ← symbolic_PI_native_scale Z hZ, mul_div_mul_left _ _
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hZ).ne')]
  have hh := ordered_relative_error_identity (A * Real.rpow Z (5 / 4)) hx
    (orderedLaplaceJump φ (A * Real.rpow Z (5 / 4)))
  unfold nativeNormalizedJump
  rw [sub_div, div_self nativeStokesMultiplier_ne_zero] at hh
  exact sub_left_inj.mp hh

/-- Full original fixed-order expansion of the actual ordered family. Its
constant may depend on the fixed order, exactly as in the original field. -/
theorem ordered_family_fixed_order_symbolic (m : ℕ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ Z : ℝ, R ≤ Z →
      ‖(family 1 (Z : ℂ) - family 0 (Z : ℂ)) /
        (piStokesMultiplier * exp (-((A * Real.rpow Z (5 / 4) : ℝ) : ℂ)) *
          (Real.rpow Z (-1 / 8) : ℂ)) -
        ∑ j ∈ Finset.range (m + 1), (actualSymbolicBCoefficient j : ℂ) *
          (Real.rpow Z (-5 * (j : ℝ) / 4) : ℂ)‖ ≤
      C * Real.rpow Z (-5 * ((m + 1 : ℕ) : ℝ) / 4) := by
  have hφ : 0 < Real.pi / 4 := by positivity
  have hφπ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨C, B, R, hC, hB, _, hgev⟩ := actual_nativeNormalizedJump_gevrey _ hφ hφπ
  obtain ⟨T, _, hordered⟩ := ordered_family_difference_laplace _ hφ hφπ
  have hlarge : Tendsto (fun Z : ℝ => A * Real.rpow Z (5 / 4)) atTop atTop := by
    simpa only [Real.rpow_eq_pow] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 4)).const_mul_atTop
        PainleveNativeActual.action_pos
  obtain ⟨U, hU⟩ := eventually_atTop.mp ((tendsto_atTop.mp hlarge) (max R T))
  refine ⟨C * B ^ (m + 1) * ((m + 1).factorial : ℝ) / A ^ (m + 1), max U 1,
    div_pos (by positivity) (pow_pos PainleveNativeActual.action_pos _),
    lt_max_of_lt_right zero_lt_one, ?_⟩
  intro Z hZ
  have hZp : 0 < Z := zero_lt_one.trans_le ((le_max_right U 1).trans hZ)
  have hx := hU Z ((le_max_left U 1).trans hZ)
  have he := hordered (A * Real.rpow Z (5 / 4)) ((le_max_right R T).trans hx)
  rw [(original_action_coordinate Z hZp).1, (original_action_coordinate Z hZp).2] at he
  have he' : family 1 (Z : ℂ) - family 0 (Z : ℂ) =
      (Real.sqrt Z : ℂ) * orderedLaplaceJump (Real.pi / 4) (A * Real.rpow Z (5 / 4)) := he
  rw [normalizedJump_original_family Z hZp _ he']
  have hs : (∑ j ∈ Finset.range (m + 1), (actualSymbolicBCoefficient j : ℂ) *
      (Real.rpow Z (-5 * (j : ℝ) / 4) : ℂ)) =
      ∑ j ∈ Finset.range (m + 1), (jumpCoefficient j : ℂ) /
        ((A * Real.rpow Z (5 / 4) : ℝ) : ℂ) ^ j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hp := congrArg (fun x : ℝ => (x : ℂ)) (original_action_inverse_power Z hZp j)
    dsimp [actualSymbolicBCoefficient]
    push_cast at hp ⊢
    linear_combination -(jumpCoefficient j : ℂ) * hp
  rw [hs]
  apply (hgev (m + 1) _ ((le_max_left R T).trans hx)).trans_eq
  rw [div_eq_mul_inv, ← one_div, original_action_inverse_power Z hZp (m + 1)]
  ring

end WP.Analysis.PainleveOrderedJumpActual
