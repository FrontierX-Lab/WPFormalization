import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualOrderedSpectralReflection
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicFrameLimits
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleSpectralRaySides

/-! The original principal-sheet infinity normalization commutes with reflection. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveInfinityActual PainleveKapaevActual
open PainleveLowerActual PainleveSpectralConeActual PainleveVerticalActual
open scoped Topology ComplexConjugate

private lemma complex_real_cpow_reflection {z : ℂ} (hz : z.arg ≠ Real.pi) (s : ℝ) :
    (conj z) ^ (s : ℂ) = conj (z ^ (s : ℂ)) := by
  simpa only [conj_ofReal] using Complex.conj_cpow z (s : ℂ) hz

private lemma branchQuarter_reflection {z : ℂ} (hz : z.arg ≠ Real.pi) :
    branchQuarter (conj z) = conj (branchQuarter z) := by
  simpa only [branchQuarter, ofReal_div, ofReal_one, ofReal_ofNat] using
    complex_real_cpow_reflection hz (1 / 4)

private lemma branchRoot_reflection {z : ℂ} (hz : z.arg ≠ Real.pi) :
    branchRoot (conj z) = conj (branchRoot z) := by
  simpa only [branchRoot, ofReal_div, ofReal_one, ofReal_ofNat] using
    complex_real_cpow_reflection hz (1 / 2)

/-- The exact infinity phase reflects on its literal principal sheet at real deformation. -/
theorem infinityTheta_ordered_reflection {x z : ℂ} (hx : conj x = x) (hz : z.arg ≠ Real.pi) :
    infinityTheta x (conj z) = conj (infinityTheta x z) := by
  unfold infinityTheta
  have hpow : (conj z) ^ (5 / 2 : ℂ) = conj (z ^ (5 / 2 : ℂ)) := by
    simpa only [ofReal_div, ofReal_ofNat] using complex_real_cpow_reflection hz (5 / 2)
  rw [hpow, branchRoot_reflection hz, map_add, map_mul, map_mul, map_div₀, hx]
  norm_num [map_ofNat]

private lemma infinityUnit_map_conj : infinityUnit.map conj = infinityUnit := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [infinityUnit, Matrix.smul_apply, smul_eq_mul]

/-- The inverse quarter-root gauge is reflected with its exact original real matrix. -/
theorem branchGaugeInv_reflection {z : ℂ} (hz : z.arg ≠ Real.pi) :
    branchGaugeInv (conj z) = (branchGaugeInv z).map conj := by
  rw [branchGaugeInv, branchGaugeInv, Matrix.map_mul (f := conj), infinityUnit_map_conj,
    branchQuarter_reflection hz]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma phaseDiagonal_reflection (w : ℂ) :
    phaseDiagonal (conj w) = (phaseDiagonal w).map conj := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseDiagonal, Complex.exp_conj]
  simpa only [map_neg] using Complex.exp_conj (-w)

private lemma spectralConeRay_reflection (r φ : ℝ) :
    conj (spectralConeRay r φ) = spectralConeRay r (-φ) := by
  rw [spectralConeRay, spectralConeRay, map_mul, conj_ofReal, ← exp_conj, map_mul,
    conj_I, conj_ofReal, ofReal_neg, neg_mul, mul_neg]

private theorem continuous_mat2_conj : Continuous (fun M : Mat2 => M.map conj) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun M : Mat2 => conj (M i j))
  exact Complex.continuous_conj.comp ((continuous_apply j).comp (continuous_apply i))

/-- The reflected lower frame has the original upper normalization on every interior ray. -/
theorem actualLower_frame_reflection_normalized (k : ℤ) {x : ℂ}
    (hx : conj x = x) (hReg : x ∈ actualKapaevRegularSet k)
    {φ : ℝ} (hφ : φ ∈ Ioo 0 (2 * Real.pi / 5)) :
    Tendsto (fun r : ℝ =>
      let z := spectralConeRay r φ
      branchGaugeInv z * (actualLowerEntireMatrix k x (conj z)).map conj *
        phaseDiagonal (-infinityTheta x z)) atTop (𝓝 1) := by
  have hL := (actual_spectral_identity_limits k hReg hφ).2
  have hL' := continuous_mat2_conj.continuousAt.tendsto.comp hL
  have hOne : (1 : Mat2).map conj = 1 := Matrix.map_one conj (map_zero _) (map_one _)
  rw [hOne] at hL'
  apply hL'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  let z := spectralConeRay r φ
  have hφ' : φ ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
  have hArg : z.arg ≠ Real.pi := by
    rw [show z.arg = φ from arg_spectralRay hr hφ']
    exact ne_of_lt (by linarith [hφ.2, Real.pi_pos])
  have hCancel (M : Mat2) : (M.map conj).map conj = M := by
    ext i j
    exact conj_conj _
  have hD := phaseDiagonal_reflection (-infinityTheta x z)
  rw [map_neg, ← infinityTheta_ordered_reflection hx hArg] at hD
  change (actualLowerSpectralNormalization k x (spectralConeRay r (-φ))).map conj =
    branchGaugeInv z * (actualLowerEntireMatrix k x (conj z)).map conj *
      phaseDiagonal (-infinityTheta x z)
  rw [← spectralConeRay_reflection, ← show z = spectralConeRay r φ from rfl,
    actualLowerSpectralNormalization, Matrix.map_mul (f := conj), Matrix.map_mul (f := conj),
    branchGaugeInv_reflection hArg, hCancel, hD, hCancel]

end WP.Analysis.PainleveKapaevSaddleActual
