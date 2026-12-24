import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Source
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangOrbital

/-! The literal all-repetition waist weight for a bounded Borel Huang test.
The physical Jacobian cancels the crude number of repetitions. In particular
the test need not be smooth or vanish at zero. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory WP.Task2.CoefficientsWindows
open WP.V5.CoefficientsVolume.SimpleWaist
open WP.V5.Stage1.PositivePlanar.Weighted
namespace WP.V5.FixedSimple

theorem waist_jacobian_bound (f : ℝ → ℝ) (T B L : ℝ)
    (hf : WP.V5.Spectral.HuangTest f T B) (R : ℝ) (hL : L ∈ Icc (0 : ℝ) R) :
    L * |simpleWaistWeight f L| ≤ 2 * B * (max 1 T + R) := by
  rcases hf with ⟨hT,hB,hm,he,hbound,hzero⟩
  by_cases hL0 : L = 0
  · subst L
    simp only [zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) hB)
      (add_nonneg (zero_le_one.trans (le_max_left _ _)) hL.2)
  have hLp : 0 < L := lt_of_le_of_ne hL.1 (Ne.symm hL0)
  let N : ℕ := ⌊max 1 T / L⌋₊ + 1
  have hz : ∀ x : ℝ, max 1 T < x → f x = 0 := by
    intro x hx
    exact hzero x ((le_max_right 1 T).trans_lt (hx.trans_le (le_abs_self x)))
  have hN : (N : ℝ) * L ≤ max 1 T + L := by
    have hh := Nat.floor_le (div_nonneg (zero_le_one.trans (le_max_left (1 : ℝ) T)) hLp.le)
    have hh' := (le_div_iff₀ hLp).mp hh
    dsimp only [N]
    push_cast
    nlinarith
  calc
    _ ≤ L * ∑ m ∈ Finset.range N,
        |L * f (((m : ℝ)+1)*L) / Real.sinh (((m : ℝ)+1)*L/2)| := by
      apply mul_le_mul_of_nonneg_left _ hLp.le
      rw [waist_eq_finite_sum f (max 1 T) L (le_max_left _ _) hLp hz]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ L * ∑ _m ∈ Finset.range N, 2 * B := by
      apply mul_le_mul_of_nonneg_left _ hLp.le
      apply Finset.sum_le_sum
      intro m _
      exact (waist_summand_bound f B L hB hbound hLp m).trans
        (div_le_self (by positivity) (by have := Nat.cast_nonneg (α := ℝ) m; linarith))
    _ = 2 * B * ((N : ℝ)*L) := by simp; ring
    _ ≤ 2 * B * (max 1 T + R) :=
      mul_le_mul_of_nonneg_left (hN.trans (add_le_add_right hL.2 _)) (by positivity)

theorem huang_waist_jacobian_integrable (f : ℝ → ℝ) (T B : ℝ)
    (hf : WP.V5.Spectral.HuangTest f T B) (R : ℝ) :
    IntegrableOn (fun L => simpleWaistWeight f L * L) (Icc (0 : ℝ) R) := by
  have hb : IntegrableOn (fun _ : ℝ => 2 * B * (max 1 T + R)) (Icc (0 : ℝ) R) :=
    continuousOn_const.integrableOn_Icc
  have hm : Measurable (fun L => simpleWaistWeight f L * L) :=
    (waist_weight_measurable f hf.2.2.1).mul measurable_id
  apply hb.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hL.1,mul_comm]
  exact waist_jacobian_bound f T B L hf R hL

end WP.V5.FixedSimple
