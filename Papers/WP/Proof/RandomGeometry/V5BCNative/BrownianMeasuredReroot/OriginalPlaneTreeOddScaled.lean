import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddTightness
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddWeak

/-! Transfer the simple bridge characteristic functions to the original arity scale. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
open WP.V5.Brownian.BC WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev a := actualBCMarkedProjectionVariance (1, 0)
private def scaled (x : C(I, ℝ)) := Real.sqrt a • x
private def path (m : ℕ) := ((uniform m).map (fun w => w.rootedPath.1)).toMeasure
private def law (m : ℕ) : ProbabilityMeasure C(I, ℝ) :=
  ⟨((uniform m).map (fun w => scaled w.rootedPath.1)).toMeasure, inferInstance⟩

private theorem continuous_scaled : Continuous scaled := by unfold scaled; fun_prop

private theorem law_eq (m : ℕ) : (law m : Measure C(I, ℝ)) = (path m).map scaled := by
  unfold path
  rw [PMF.toMeasure_map _ _ continuous_scaled.measurable, PMF.map_comp]
  rfl

private theorem tight_scaled :
    IsTightMeasureSet (range (fun m => (law m : Measure C(I, ℝ)))) := by
  refine (tight_odd_path.map continuous_scaled).subset ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨path m, ⟨m, rfl⟩, (law_eq m).symm⟩

theorem tendsto_scaled_odd_path
    (h : ∀ (k : ℕ) (t : Fin k → I) (c : Fin k → ℝ),
      Tendsto (fun m => ∫ x, Complex.exp (((∑ i, c i * x (t i) : ℝ) : ℂ) * Complex.I)
        ∂((uniform m).map (fun w => w.rootedPath.1)).toMeasure) atTop
        (𝓝 (Complex.exp (((-(∑ i, ∑ j, c i * c j *
          (min (t i : ℝ) (t j : ℝ) - (t i : ℝ) * (t j : ℝ))) / 2 : ℝ) : ℂ))))) :
    Tendsto (β := ProbabilityMeasure C(I, ℝ)) (fun m => (⟨((uniform m).map (fun w =>
      Real.sqrt (actualBCMarkedProjectionVariance (1, 0)) • w.rootedPath.1)).toMeasure,
      inferInstance⟩ : ProbabilityMeasure C(I, ℝ))) atTop (𝓝 (actualMarkedBridgeWienerLaw 0)) := by
  apply tendsto_of_linear_char law tight_scaled
  intro k t c
  let d (i : Fin k) := c i * Real.sqrt a
  have hv : 0 ≤ a := (actualBCMarkedProjectionVariance_pos _ (Or.inl one_ne_zero)).le
  have hc : Continuous (fun x : C(I, ℝ) =>
      Complex.exp (((∑ i, c i * x (t i) : ℝ) : ℂ) * Complex.I)) := by fun_prop
  have he (x : C(I, ℝ)) : (∑ i, c i * (scaled x) (t i)) = ∑ i, d i * x (t i) := by
    apply Finset.sum_congr rfl
    intro i _
    change c i * (Real.sqrt a * x (t i)) = _
    exact (mul_assoc _ _ _).symm
  have hd (i j : Fin k) : d i * d j = a * (c i * c j) := by
    unfold d
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hv, mul_comm]
  have hlim := h k t d
  simp_rw [hd, mul_assoc a, ← Finset.mul_sum] at hlim
  simp_rw [law_eq, integral_map continuous_scaled.measurable.aemeasurable
    hc.aestronglyMeasurable, he]
  exact hlim

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
