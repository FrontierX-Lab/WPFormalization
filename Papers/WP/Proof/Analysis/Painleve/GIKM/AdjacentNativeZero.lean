import Papers.WP.Proof.Analysis.Painleve.GIKM.AdjacentNativeSmall
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCCHData

/-! The actual CCH selected limit forces the actual index-one upper
parameter to vanish. Its actual zero-parameter representation then matches
the negative-angle Borel ray. No matching premise is introduced. -/
noncomputable section
namespace WP.Analysis.PainleveAdjacentActual
open Complex Set Filter PainleveNativeActual PainleveGIKMActual PainleveCCHActual
open PainleveBorel PainleveNativeStable
open WP.External.PainleveAnalytic hiding action
open scoped Topology

/-- Algebraic fourth-order decay on the actual selected imaginary ray gives
zero selected amplitude directly, with the principal square root. -/
theorem family_one_selected_amplitude_zero :
    Tendsto (fun t : ℝ => Complex.sqrt (ray (Real.pi / 2) t) *
      Complex.exp (ray (Real.pi / 2) t) * nativeTransform (family 1) (ray (Real.pi / 2) t))
      atTop (𝓝 0) := by
  obtain ⟨C, R, _hC, _hR, hd⟩ := family_one_native_selected_decay
  have hpow : Tendsto (fun t : ℝ => t ^ (-7 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 2)
  have hlim : Tendsto (fun t : ℝ => C * t ^ (-7 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop (1 : ℝ)] with t htR ht1
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hNR : ‖ray (Real.pi / 2) t‖ = t := by
    unfold ray
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, Complex.norm_exp]
    simp
  have hRe : (ray (Real.pi / 2) t).re = 0 := by
    simp [ray, Complex.exp_re]
  have hNE : ‖Complex.exp (ray (Real.pi / 2) t)‖ = 1 := by
    rw [Complex.norm_exp, hRe, Real.exp_zero]
  have hNS : ‖Complex.sqrt (ray (Real.pi / 2) t)‖ = Real.sqrt t := by
    rw [PainleveSectorStable.complex_norm_sqrt, hNR]
  have hb := hd t htR
  simp only [Real.rpow_eq_pow] at hb
  rw [norm_mul, norm_mul, hNE, hNS, mul_one]
  calc
    _ ≤ Real.sqrt t * (C * t ^ (-4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ = C * t ^ (-7 / 2 : ℝ) := by
      have hp : t ^ (1 / 2 : ℝ) * t ^ (-4 : ℝ) = t ^ (-7 / 2 : ℝ) := by
        rw [← Real.rpow_add ht0]
        congr 1
        norm_num
      rw [Real.sqrt_eq_rpow]
      calc
        _ = C * (t ^ (1 / 2 : ℝ) * t ^ (-4 : ℝ)) := by ring
        _ = _ := by rw [hp]

/-- The true actual parameter, already identified with the selected CCH
limit, is zero for the same actual family member. -/
theorem family_one_actual_parameter_zero :
    actualRealStableParameter .upper (nativeTransform (family 1)) = 0 := by
  have hlim := actualCCHData.parameter_limit .upper (nativeTransform (family 1))
    family_one_nativeSmall
  simp only [sideSign, one_mul] at hlim
  exact tendsto_nhds_unique hlim family_one_selected_amplitude_zero

/-- Literal actual zero-parameter representation: index one uses the
negative Borel angle, for every original allowed positive phi. -/
theorem family_one_native_laplace (φ : ℝ) (hφ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    ∃ R : ℝ, 0 < R ∧ ∀ ξ : ℝ, R ≤ ξ →
      nativeTransform (family 1) (ξ : ℂ) = laplaceAlong slitBorelH (-φ) ξ := by
  have he := actualCCHData.zero_parameter_sum .upper (nativeTransform (family 1))
    family_one_nativeSmall family_one_actual_parameter_zero φ hφ hφπ
  simpa only [sideSign, one_mul, neg_one_mul, actualCCHData_H0] using he

/-- Agreement is derived from the same actual negative-angle Laplace sum;
it is not an additional equality hypothesis. -/
theorem family_one_native_real_tail :
    ∃ R : ℝ, 0 < R ∧ ∀ ξ : ℝ, R ≤ ξ →
      nativeTransform (family 1) (ξ : ℂ) = actualNativeSolution .upper (ξ : ℂ) := by
  obtain ⟨R, hR, hh⟩ := family_one_native_laplace (Real.pi / 4) (by positivity)
    (by linarith [Real.pi_pos])
  obtain ⟨T, _hT, hg⟩ := actualNativeSolution_original_ray .upper (Real.pi / 4)
    (by positivity) (by linarith [Real.pi_pos])
  refine ⟨max R T, lt_max_of_lt_left hR, ?_⟩
  intro ξ hξ
  exact (hh ξ ((le_max_left _ _).trans hξ)).trans
    (by simpa only [sideSign, one_mul, neg_one_mul] using
      (hg ξ ((le_max_right _ _).trans hξ)).symm)

end WP.Analysis.PainleveAdjacentActual
