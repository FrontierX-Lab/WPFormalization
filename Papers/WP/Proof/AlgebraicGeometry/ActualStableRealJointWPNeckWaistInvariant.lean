import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistMean

/-! Averaging phase corrections over a finite family of commuting short waist flows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open MeasureTheory
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
variable {x : E}
local notation "A" => I → ℝ
local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


omit [Fintype I] in
theorem waistMean_shift (S : List I) (k : ℝ) (f : (A) → ℂ) (i : I) (r : ℝ) (u : A) :
    waistMean k S (f ∘ waistShift i r) u = waistMean k S f (waistShift i r u) := by
  induction S generalizing u with
  | nil => rfl
  | cons j S ih =>
    rw [waistMean, waistMean]
    refine congrArg (· / (k : ℂ)) (intervalIntegral.integral_congr fun s _ => ?_)
    rw [ih, waistShift_comm]

omit [Fintype I] in
theorem waistMean_fixed (S : List I) (k : ℝ) (f : (A) → ℂ) (i : I) (hi : i ∈ S)
    (hp : ∀ u, f (waistShift i k u) = f u) (r : ℝ) (u : A) :
    waistMean k S f (waistShift i r u) = waistMean k S f u := by
  induction S generalizing u with
  | nil => simp at hi
  | cons j S ih =>
    rw [waistMean, waistMean]
    rcases List.mem_cons.mp hi with he|hi'
    · subst j
      let g := fun s => waistMean k S f (waistShift i s u)
      have ha : Periodic g k := by
        intro s
        change waistMean k S f (waistShift i (s + k) u) = _
        rw [add_comm, ← waistShift_sum, ← waistMean_shift,
          show f ∘ waistShift i k = f from funext hp]
      simp_rw [waistShift_sum]
      exact congrArg (· / (k : ℂ)) (shift_integral_complex ha r)
    refine congrArg (· / (k : ℂ)) (intervalIntegral.integral_congr fun s _ => ?_)
    rw [waistShift_comm, ih hi']

theorem waistMean_add (S : List I) {k : ℝ} (hk : 0 < k) {f : (A) → ℂ}
    (hf : ∀ u, ContDiffAt ℝ 1 f u) (c : ℂ) (u : A) :
    waistMean k S (fun v => f v + c) u = waistMean k S f u + c := by
  induction S generalizing u with
  | nil => rfl
  | cons i S ih =>
    rw [waistMean, waistMean]
    simp_rw [ih]
    have hc : Continuous (fun r => waistMean k S f (waistShift i r u)) :=
      (waistMean_smooth S hk hf).continuous.comp
        ((waistShift_regular i).continuous.comp (continuous_const.prodMk continuous_id))
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      (intervalIntegrable_const), intervalIntegral.integral_const, sub_zero, Complex.real_smul,
      add_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hk.ne')]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
