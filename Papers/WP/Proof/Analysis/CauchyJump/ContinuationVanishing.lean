module

public import Papers.WP.Proof.Analysis.CauchyJump.CompactDistributionSupport
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Distributions Topology

namespace WP.V5.Task2.CriticalMoving.CauchyJump

private theorem real_line_shift_dist (x ε : ℝ) :
    dist ((x : ℂ) + Complex.I * (ε : ℂ)) (x : ℂ) = |ε| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul]
  simp

private theorem real_line_double_shift_dist (x ε : ℝ) :
    dist ((x : ℂ) + Complex.I * (ε : ℂ)) ((x : ℂ) - Complex.I * (ε : ℂ)) = 2 * |ε| := by
  rw [dist_eq_norm, show (x : ℂ) + Complex.I * (ε : ℂ) -
    ((x : ℂ) - Complex.I * (ε : ℂ)) = (2 : ℂ) * (Complex.I * (ε : ℂ)) by ring,
    norm_mul, norm_mul]
  norm_num

private theorem continuation_jump_tendsto_zero (B G : ℂ → ℂ)
    {U : Set ℂ} (hU : IsOpen U) (hG : ContinuousOn G U)
    (hEq : ∀ z ∈ U, z.im ≠ 0 → G z = B z) (φ : SupportTest)
    (hφ : tsupport φ ⊆ {x : ℝ | (x : ℂ) ∈ U}) :
    Tendsto (fun h : ℝ ↦ ∫ x : ℝ, (φ x : ℂ) *
      (B ((x : ℂ) + Complex.I * (h : ℂ)) - B ((x : ℂ) - Complex.I * (h : ℂ))))
      (𝓝[>] 0) (𝓝 0) := by
  let K := tsupport φ
  have hKc : IsCompact K := φ.hasCompactSupport
  let L : Set ℂ := Complex.ofReal '' K
  have hLc : IsCompact L := hKc.image Complex.continuous_ofReal
  have hLU : L ⊆ U := by
    rintro z ⟨x, hx, rfl⟩
    exact hφ hx
  obtain ⟨r, hr, hrU⟩ := hLc.exists_cthickening_subset_open hU hLU
  let C := Metric.cthickening r L
  have hCc : IsCompact C := hLc.cthickening
  have hUnif := hCc.uniformContinuousOn_of_continuous (hG.mono hrU)
  obtain ⟨bound, hBound⟩ := hKc.exists_bound_of_continuousOn φ.contDiff.continuous.continuousOn
  let M := max 0 bound
  have hM : 0 ≤ M := le_max_left _ _
  let m := (volume : Measure ℝ).real K
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / ((M + 1) * (m + 1))
  have hD : 0 < (M + 1) * (m + 1) := mul_pos (by linarith) (by linarith)
  have hη : 0 < η := div_pos hε hD
  obtain ⟨δ, hδ, hDiff⟩ := Metric.uniformContinuousOn_iff.mp hUnif η hη
  have hmin : 0 < min r (δ / 2) := lt_min hr (half_pos hδ)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hmin)] with h hh hsmall
  have hh0 : 0 < h := hh
  have ht : h < r := (lt_min_iff.mp hsmall).1
  have ht' : 2 * h < δ := by linarith [(lt_min_iff.mp hsmall).2]
  let J (x : ℝ) : ℂ := (φ x : ℂ) *
    (B ((x : ℂ) + Complex.I * (h : ℂ)) - B ((x : ℂ) - Complex.I * (h : ℂ)))
  have hPoint : ∀ x, ‖J x‖ ≤ K.indicator (fun _ ↦ M * η) x := by
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have hxL : (x : ℂ) ∈ L := mem_image_of_mem _ hx
      let xPlus := (x : ℂ) + Complex.I * (h : ℂ)
      let xMinus := (x : ℂ) - Complex.I * (h : ℂ)
      have hp : xPlus ∈ C := Metric.mem_cthickening_of_dist_le _ _ _ _ hxL (by
        rw [real_line_shift_dist, abs_of_pos hh0]
        exact ht.le)
      have hm' : xMinus ∈ C := Metric.mem_cthickening_of_dist_le _ _ _ _ hxL (by
        have hxNeg : xMinus = (x : ℂ) + Complex.I * (↑(-h) : ℂ) := by
          dsimp [xMinus]
          push_cast
          ring
        rw [hxNeg]
        rw [real_line_shift_dist, abs_neg, abs_of_pos hh0]
        exact ht.le)
      have hpx : xPlus.im ≠ 0 := by simp [xPlus, Complex.mul_im, hh0.ne']
      have hmx : xMinus.im ≠ 0 := by simp [xMinus, Complex.mul_im, hh0.ne']
      have hClose : ‖B xPlus - B xMinus‖ < η := by
        rw [← hEq xPlus (hrU hp) hpx, ← hEq xMinus (hrU hm') hmx, ← dist_eq_norm]
        apply hDiff xPlus hp xMinus hm'
        rw [real_line_double_shift_dist, abs_of_pos hh0]
        exact ht'
      change ‖(φ x : ℂ) * (B xPlus - B xMinus)‖ ≤ M * η
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul ((hBound x hx).trans (le_max_right _ _)) hClose.le (norm_nonneg _) hM
    · have hx0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [J, hx, hx0]
  have hInt : Integrable (K.indicator (fun _ ↦ M * η)) volume :=
    (integrableOn_const hKc.measure_lt_top.ne).integrable_indicator hKc.measurableSet
  change dist (∫ x, J x) 0 < ε
  rw [dist_zero_right]
  calc
    ‖∫ x, J x‖ ≤ ∫ x, ‖J x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, K.indicator (fun _ ↦ M * η) x := integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) hInt (ae_of_all _ hPoint)
    _ = (m * M) * η := by rw [integral_indicator_const _ hKc.measurableSet]; ring
    _ < ε := by
      have hStrict : m * M < (M + 1) * (m + 1) := by nlinarith
      have hε' : (M + 1) * (m + 1) * η = ε := by dsimp [η]; field_simp
      exact hε' ▸ mul_lt_mul_of_pos_right hStrict hη

/-- A continuation whose two half-plane restrictions agree with the Cauchy
transform forces the original distribution to vanish on its real trace. -/
theorem vanishes_of_continuation_and_jump (T : SupportDistribution) (B : ℂ → ℂ)
    (hJump : ∀ φ : SupportTest, Tendsto (fun h : ℝ ↦ ∫ x : ℝ, (φ x : ℂ) *
      (B ((x : ℂ) + Complex.I * (h : ℂ)) - B ((x : ℂ) - Complex.I * (h : ℂ))))
      (𝓝[>] 0) (𝓝 (-2 * (Real.pi : ℂ) * Complex.I * T φ)))
    (U : Set ℂ) (hU : IsOpen U)
    (hContinuation : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧
      ∀ z ∈ U, z.im ≠ 0 → G z = B z) :
    Distribution.IsVanishingOn (fun φ : SupportTest ↦ T φ) {x : ℝ | (x : ℂ) ∈ U} := by
  obtain ⟨G, hG, hEq⟩ := hContinuation
  intro φ hφ
  have h0 := continuation_jump_tendsto_zero B G hU hG.continuousOn hEq φ hφ
  have h := tendsto_nhds_unique (hJump φ) h0
  apply (mul_eq_zero.mp h).resolve_left
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

end WP.V5.Task2.CriticalMoving.CauchyJump
