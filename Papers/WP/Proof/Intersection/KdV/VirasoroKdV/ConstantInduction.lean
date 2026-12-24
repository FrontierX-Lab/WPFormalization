import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.StringDerivation

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

@[simp] theorem stringDerivation_C (a : ℚ) : stringDerivation (MvPowerSeries.C a) = 0 :=
  stringDerivation.map_algebraMap a

/-- An affine string residual cannot have a nonzero constant value when its
second spatial derivative vanishes. This holds for arbitrary formal series. -/
theorem eq_constant_of_string_constant_of_spatial_twice (f : TimeSeries) (c : ℚ)
    (hS : stringDerivation f = MvPowerSeries.C c)
    (hD : spatialDerivative (spatialDerivative f) = 0) :
    f = MvPowerSeries.C (MvPowerSeries.coeff 0 f) ∧ c = 0 := by
  have hSD := congrArg spatialDerivative hS
  simp only [stringDerivation_apply, stringVectorField, map_sub,
    spatialDerivative_timeShift, hD, zero_sub, MvPowerSeries.pderiv_C] at hSD
  have hTD : timeShift (spatialDerivative f) = 0 := neg_eq_zero.mp hSD
  have hc := eq_constant_of_timeShift_eq_zero (spatialDerivative f) hTD
  have hT : timeShift f = MvPowerSeries.C (MvPowerSeries.coeff 0 (spatialDerivative f)-c) := by
    rw [map_sub]
    change spatialDerivative f-timeShift f = MvPowerSeries.C c at hS
    rw [hc] at hS
    linear_combination -hS
  have hf := ((timeShift_eq_constant_iff _ _).mp hT).2
  refine ⟨hf, ?_⟩
  rw [hf, stringDerivation_C] at hS
  exact MvPowerSeries.C_injective (by simpa only [map_zero] using hS.symm)

theorem formalLenardOperator_zero : formalLenardOperator 0 = 0 := by
  simp [formalLenardOperator, Function.iterate_succ_apply']

/-- A constant preceding residual forces the next residual to be constant and
also forces the preceding constant to vanish. -/
theorem virasoro_constant_step (f g : TimeSeries) (a : ℚ) (ha : a ≠ 0)
    (hf : f = MvPowerSeries.C (MvPowerSeries.coeff 0 f))
    (hK : formalLenardOperator (spatialDerivative f) = spatialDerivative (spatialDerivative g))
    (hS : stringDerivation g = a • f) :
    g = MvPowerSeries.C (MvPowerSeries.coeff 0 g) ∧ f = 0 := by
  have hD : spatialDerivative (spatialDerivative g) = 0 := by
    rw [← hK, hf, MvPowerSeries.pderiv_C, formalLenardOperator_zero]
  have hS' : stringDerivation g = MvPowerSeries.C (a*MvPowerSeries.coeff 0 f) := by
    rw [hS, hf, Algebra.smul_def]
    exact (map_mul _ _ _).symm
  obtain ⟨hg, hc⟩ := eq_constant_of_string_constant_of_spatial_twice g _ hS' hD
  have hc0 : MvPowerSeries.coeff 0 f = 0 := (mul_eq_zero.mp hc).resolve_left ha
  exact ⟨hg, by rw [hf, hc0, map_zero]⟩

/-- Uniform algebraic vanishing mechanism: spatial recursion and string lowering
eliminate every residual, without computing any higher-index constant. -/
theorem virasoro_family_eq_zero (w : ℕ → TimeSeries)
    (hS0 : stringDerivation (w 0) = 0)
    (hD0 : spatialDerivative (spatialDerivative (w 0)) = 0)
    (hK : ∀ n, formalLenardOperator (spatialDerivative (w n)) =
      spatialDerivative (spatialDerivative (w (n+1))))
    (hS : ∀ n, stringDerivation (w (n+1)) = (2*(n:ℚ)+4) • w n) :
    ∀ n, w n = 0 := by
  have hconst (n : ℕ) : w n = MvPowerSeries.C (MvPowerSeries.coeff 0 (w n)) := by
    induction n with
    | zero =>
      exact (eq_constant_of_string_constant_of_spatial_twice (w 0) 0
        (by simpa only [map_zero] using hS0) hD0).1
    | succ n ih =>
      exact (virasoro_constant_step (w n) (w (n+1)) _ (by positivity) ih (hK n) (hS n)).1
  intro n
  exact (virasoro_constant_step (w n) (w (n+1)) _ (by positivity)
    (hconst n) (hK n) (hS n)).2

end WP.Analysis.DifferentialPolynomials
