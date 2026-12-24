module

public import Papers.WP.Proof.Analysis.CauchyJump.PoissonConvolution
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Task2.CriticalMoving.CauchyJump

private theorem exists_poisson_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ (∫ t in {t : ℝ | R < |t|}, poissonDensity 1 t) < ε := by
  let D (n : ℕ) : Set ℝ := {t | (n : ℝ) < |t|}
  have hD (n : ℕ) : MeasurableSet (D n) :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hAnti : Antitone D := by
    intro m n hmn t ht
    change (m : ℝ) < |t|
    change (n : ℝ) < |t| at ht
    exact lt_of_le_of_lt (Nat.cast_le.mpr hmn) ht
  have hInter : (⋂ n, D n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    exact (not_lt_of_ge hn.le) (mem_iInter.mp ht n)
  have hLimit := tendsto_setIntegral_of_antitone hD hAnti
    ⟨0, (poissonDensity_integrable one_pos).integrableOn (s := D 0)⟩
  rw [hInter, setIntegral_empty] at hLimit
  have hEv : ∀ᶠ n : ℕ in atTop, (∫ t in D n, poissonDensity 1 t) < ε :=
    hLimit (Iio_mem_nhds hε)
  obtain ⟨n, hn⟩ := hEv.exists
  exact ⟨n, Nat.cast_nonneg n, hn⟩

/-- The Poisson convolution converges uniformly on the real line for bounded
uniformly continuous tests. The normalization is the one in the resolvent jump. -/
theorem poissonConvolution_uniform_error {f : ℝ → ℝ}
    (hf : UniformContinuous f) {M : ℝ} (hM : 0 ≤ M)
    (hFbound : ∀ x, ‖f x‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x, ‖poissonConvolution h f x - f x‖ < ε := by
  have hMass := integral_poissonDensity one_pos
  have hk := poissonDensity_integrable one_pos
  have hM1 : 0 < M + 1 := by linarith
  obtain ⟨R, hR, hTail⟩ :=
    exists_poisson_tail (div_pos hε (mul_pos (show 0 < (4 : ℝ) by norm_num) hM1))
  let D : Set ℝ := {t | R < |t|}
  have hDm : MeasurableSet D := (isOpen_lt continuous_const continuous_abs).measurableSet
  obtain ⟨δ, hδ, hNear⟩ := Metric.uniformContinuous_iff.mp hf (ε / 2) (half_pos hε)
  have hR1 : 0 < R + 1 := by linarith
  have hSmall : 0 < δ / (R + 1) := div_pos hδ hR1
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hSmall)] with h hh ht
  have hh0 : 0 < h := hh
  have hHR : h * (R + 1) < δ := (lt_div_iff₀ hR1).mp ht
  intro x
  let W := fun t : ℝ ↦ poissonDensity 1 t
  let F := fun t : ℝ ↦ W t * f (x - h * t)
  have hF : Integrable F volume := hk.mul_bdd
    ((hf.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (ae_of_all _ fun t ↦ hFbound (x - h * t))
  have hConst : Integrable (fun t ↦ W t * f x) volume := hk.mul_const _
  have hDiff : poissonConvolution h f x - f x =
      ∫ t, W t * (f (x - h * t) - f x) := by
    rw [poissonConvolution_eq_average hh0]
    simp_rw [mul_sub]
    rw [integral_sub hF hConst, integral_mul_const, hMass, one_mul]
  rw [hDiff]
  let Q := fun t : ℝ ↦ (ε / 2) * W t
  let Tail := D.indicator (fun t ↦ (2 * M) * W t)
  have hQ : Integrable Q volume := hk.const_mul _
  have hI : Integrable Tail volume := (hk.const_mul (2 * M)).integrableOn.integrable_indicator hDm
  have hPoint (t : ℝ) : ‖W t * (f (x - h * t) - f x)‖ ≤ Q t + Tail t := by
    have hw0 : 0 ≤ W t := poissonDensity_nonneg one_pos t
    rw [norm_mul, Real.norm_of_nonneg hw0]
    by_cases htD : t ∈ D
    · rw [show Tail t = _ from indicator_of_mem htD _]
      have htri : ‖f (x - h * t) - f x‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hFbound (x - h * t), hFbound x])
      have hweight := mul_le_mul_of_nonneg_left htri hw0
      have hQ0 : 0 ≤ Q t := mul_nonneg (half_pos hε).le hw0
      linarith only [hQ0, hweight, mul_comm (W t) (2 * M)]
    · rw [show Tail t = 0 from indicator_of_notMem htD _ , add_zero]
      have habs : |t| ≤ R := le_of_not_gt htD
      have htMul : h * |t| < δ :=
        (mul_le_mul_of_nonneg_left (habs.trans (le_add_of_nonneg_right zero_le_one)) hh0.le).trans_lt hHR
      have hdist : dist (x - h * t) x < δ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hh0]
        exact htMul
      have hLip := hNear hdist
      rw [dist_eq_norm] at hLip
      have hbound := mul_le_mul_of_nonneg_left hLip.le hw0
      exact hbound.trans_eq (mul_comm _ _)
  calc
    _ ≤ ∫ t, ‖W t * (f (x - h * t) - f x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, Q t + Tail t := integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (hQ.add hI) (ae_of_all _ hPoint)
    _ = ε / 2 + 2 * M * ∫ t in D, W t := by
      rw [integral_add hQ hI]
      dsimp [Q, Tail, W]
      rw [integral_const_mul, hMass, mul_one, integral_indicator hDm, integral_const_mul]
    _ < ε := by
      have hn : 0 ≤ ∫ t in D, W t :=
        integral_nonneg fun t ↦ poissonDensity_nonneg one_pos t
      have hTail' : (∫ t in D, W t) < ε / (4 * (M + 1)) := hTail
      have hTailLt : (2 * (M + 1)) * (∫ t in D, W t) < ε / 2 := by
        have hT := mul_lt_mul_of_pos_left hTail' (show 0 < 2 * (M + 1) by positivity)
        have he : 2 * (M + 1) * (ε / (4 * (M + 1))) = ε / 2 := by
          field_simp
          norm_num
        exact he ▸ hT
      have hMtail := mul_le_mul_of_nonneg_right (show 2 * M ≤ 2 * (M + 1) by linarith) hn
      linarith only [hTailLt, hMtail]

end WP.V5.Task2.CriticalMoving.CauchyJump
