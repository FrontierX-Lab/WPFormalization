import Papers.WP.Proof.Topology.Clutching.ClosedIntervalLogIntegral

/-! Exact comparison with the existing normalizedLoop(phaseMap f) used by
actual clutching maps. Parameter t runs from 0 to 1 once counterclockwise. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Analysis.WindingLogIntegral
open Set Topology WP.CircleLift MeasureTheory
open scoped unitInterval ContDiff

def equatorProfile (f : C(Circle, ℂ)) (t : ℝ) : ℂ :=
  f (Circle.exp (2 * Real.pi * t))

theorem equatorProfile_continuous (f : C(Circle, ℂ)) : Continuous (equatorProfile f) :=
  f.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))

theorem equatorProfile_closed (f : C(Circle, ℂ)) : equatorProfile f 1 = equatorProfile f 0 := by
  simp [equatorProfile]

theorem normalizedComplexPath_equator (f : C(Circle, ℂ)) (hf : ∀ z, f z ≠ 0)
    (hc : ContinuousOn (equatorProfile f) (Icc 0 1)) :
    normalizedComplexPath (equatorProfile f) hc
      (fun t _ => hf (Circle.exp (2 * Real.pi * t))) (equatorProfile_closed f) =
      normalizedLoop (phaseMap f hf) := by
  apply Path.ext
  funext t
  change phase (f (Circle.exp (2 * Real.pi * (t : ℝ)))) _ /
      phase (f (Circle.exp (2 * Real.pi * (0 : ℝ)))) _ =
    phase (f (turnLoop 1 t)) (hf _) / phase (f 1) (hf 1)
  simp only [mul_zero, Circle.exp_zero, turnLoop, Int.cast_one, one_mul]
  rfl

/-- The actual equator logarithmic integral equals the original signed
normalized-loop winding, including arbitrary f(1) ≠ 0. -/
theorem equator_integral_eq_winding (f : C(Circle, ℂ)) (hf : ∀ z, f z ≠ 0)
    (hc : ContDiffOn ℝ 1 (equatorProfile f) (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, deriv (equatorProfile f) t / equatorProfile f t) =
      (winding (normalizedLoop (phaseMap f hf)) : ℂ) * (2 * Real.pi * Complex.I) := by
  have hi := integral_deriv_div_eq_winding_on (equatorProfile f) hc
    (fun t _ => hf (Circle.exp (2 * Real.pi * t))) (equatorProfile_closed f)
  rw [normalizedComplexPath_equator] at hi
  exact hi

theorem normalized_equator_integral (f : C(Circle, ℂ)) (hf : ∀ z, f z ≠ 0)
    (hc : ContDiffOn ℝ 1 (equatorProfile f) (Icc 0 1)) :
    (1 / (2 * Real.pi * Complex.I)) *
      (∫ t in (0 : ℝ)..1, deriv (equatorProfile f) t / equatorProfile f t) =
      (winding (normalizedLoop (phaseMap f hf)) : ℂ) := by
  have hi := normalized_integral_deriv_div_on (equatorProfile f) hc
    (fun t _ => hf (Circle.exp (2 * Real.pi * t))) (equatorProfile_closed f)
  rw [normalizedComplexPath_equator] at hi
  exact hi

end WP.Analysis.WindingLogIntegral
