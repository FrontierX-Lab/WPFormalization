import Papers.WP.Proof.Analysis.Painleve.CCH.NativeACQEnergy
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeSmallFullAsymptotic

/-! Actual finite energy evolution along a ray, with its exact complex phase.
The final real-tail theorem has only the original NativeSmall input; in
particular it applies to both actual canonical native solutions. -/
noncomputable section
namespace WP.Analysis.PainleveNativeEnergy
open Complex Set Filter MeasureTheory PainleveBorel PainleveNativeAsymptotic
open WP.External.PainleveAnalytic
open scoped Topology

lemma hasDerivAt_native_ray {f : ℂ → ℂ} {v : ℂ} (φ t : ℝ)
    (hf : HasDerivAt f v (ray φ t)) :
    HasDerivAt (fun r : ℝ => f (ray φ r)) (v * exp (I * (φ : ℂ))) t := by
  have hi := (hasDerivAt_id (t : ℂ)).mul_const (exp (I * (φ : ℂ)))
  simpa only [ray, Function.comp_def, mul_one, one_mul, id_eq] using
    (hf.comp (t : ℂ) hi).comp_ofReal

/-- Oriented finite-ray energy identity; it also includes coincident and reversed endpoints. -/
theorem nativeEnergy_ray_integral (h : ℂ → ℂ) (φ a b : ℝ)
    (ha : ∀ t ∈ uIcc a b, AnalyticAt ℂ h (ray φ t))
    (hode : ∀ t ∈ uIcc a b,
      deriv (deriv h) (ray φ t) + deriv h (ray φ t) / ray φ t - h (ray φ t) -
        (h (ray φ t)) ^ 2 / 2 - (392 / 625 : ℂ) / (ray φ t) ^ 4 = 0) :
    IntervalIntegrable (fun t : ℝ => nativeEnergyFlux h (ray φ t) * exp (I * (φ : ℂ)))
      volume a b ∧
    nativeEnergy h (ray φ b) - nativeEnergy h (ray φ a) =
      ∫ t : ℝ in a..b, nativeEnergyFlux h (ray φ t) * exp (I * (φ : ℂ)) := by
  have hc : ContinuousOn (fun t : ℝ =>
      deriv (nativeEnergy h) (ray φ t) * exp (I * (φ : ℂ))) (uIcc a b) := by
    intro t ht
    exact (((nativeEnergy_analyticAt (ha t ht)).deriv.continuousAt.comp
      (show ContinuousAt (fun r : ℝ => ray φ r) t by unfold ray; fun_prop)).mul
        continuousAt_const).continuousWithinAt
  have he : EqOn (fun t : ℝ => nativeEnergyFlux h (ray φ t) * exp (I * (φ : ℂ)))
      (fun t : ℝ => deriv (nativeEnergy h) (ray φ t) * exp (I * (φ : ℂ))) (uIcc a b) := by
    intro t ht
    dsimp only
    rw [(nativeEnergy_hasDerivAt (ha t ht) (hode t ht)).deriv]
  have hi : IntervalIntegrable
      (fun t : ℝ => nativeEnergyFlux h (ray φ t) * exp (I * (φ : ℂ))) volume a b :=
    (hc.congr he).intervalIntegrable
  refine ⟨hi, ?_⟩
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_native_ray φ t (nativeEnergy_hasDerivAt (ha t ht) (hode t ht))) hi

/-- No new energy/initial-data assumption: the original NativeSmall clauses
supply analyticity, the literal native ODE and this finite real-tail evolution. -/
theorem nativeSmall_energy_real_evolution (side : Side) (h : ℂ → ℂ)
    (hn : NativeSmall side h) : ∃ R : ℝ, 0 < R ∧ ∀ a b : ℝ, R ≤ a → R ≤ b →
      IntervalIntegrable (fun t : ℝ => nativeEnergyFlux h (t : ℂ)) volume a b ∧
      nativeEnergy h (b : ℂ) - nativeEnergy h (a : ℂ) =
        ∫ t : ℝ in a..b, nativeEnergyFlux h (t : ℂ) := by
  obtain ⟨R,hR,hd⟩ := nativeSmall_cone_data side h hn (1 / 2) (by norm_num) (by norm_num)
  refine ⟨R,hR,?_⟩
  intro a b ha hb
  have hdata (t : ℝ) (ht : t ∈ uIcc a b) : AnalyticAt ℂ h (t : ℂ) ∧
      deriv (deriv h) (t : ℂ) + deriv h (t : ℂ) / (t : ℂ) - h (t : ℂ) -
        (h (t : ℂ)) ^ 2 / 2 - (392 / 625 : ℂ) / (t : ℂ) ^ 4 = 0 := by
    have hRt : R ≤ t := (le_min ha hb).trans ht.1
    have ht0 : 0 ≤ t := (hR.trans_le hRt).le
    apply hd (t : ℂ) (by simpa only [Complex.norm_of_nonneg ht0] using hRt)
    simp only [Complex.norm_of_nonneg ht0, Complex.ofReal_re]
    linarith
  simpa only [ray, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
    nativeEnergy_ray_integral h 0 a b
      (fun t ht => by simpa only [ray, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        mul_one] using (hdata t ht).1)
      (fun t ht => by simpa only [ray, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        mul_one] using (hdata t ht).2)

/-- The exact same actual canonical solution used in the ordered Stokes comparison. -/
theorem actualNativeEnergy_real_evolution (side : Side) :
    ∃ R : ℝ, 0 < R ∧ ∀ a b : ℝ, R ≤ a → R ≤ b →
      IntervalIntegrable (fun t : ℝ => nativeEnergyFlux (actualNativeSolution side) (t : ℂ))
        volume a b ∧
      actualNativeEnergy side (b : ℂ) - actualNativeEnergy side (a : ℂ) =
        ∫ t : ℝ in a..b, nativeEnergyFlux (actualNativeSolution side) (t : ℂ) :=
  nativeSmall_energy_real_evolution side _ (actualNativeSolution_nativeSmall side)

end WP.Analysis.PainleveNativeEnergy
