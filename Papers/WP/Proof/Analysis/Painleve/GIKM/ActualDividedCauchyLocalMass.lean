import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedReferenceCauchyLimit
import Papers.WP.Proof.Analysis.Painleve.GIKM.PlanarCauchyLocalMass

/-! Uniform local planar mass of the five literal oriented Cauchy integrals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle Complex MeasureTheory Metric Set PainleveCauchyActual PainleveKapaevActual
open scoped ENNReal Matrix.Norms.Elementwise

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private theorem cauchy_scaled_local_mass {T : Type} [MeasurableSpace T]
    {μ : Measure T} [SFinite μ] {γ g : T → ℂ} (hγ : Measurable γ) (hg : Integrable g μ)
    (c : ℂ) :
    Measurable (fun z => c * offContourCauchyIntegral μ γ g z) ∧
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ p : ℂ,
        (∫⁻ z in ball p 1, ‖c * offContourCauchyIntegral μ γ g z‖ₑ) ≤ C := by
  have hM := measurable_offContourCauchyIntegral hγ hg
  refine ⟨measurable_const.mul hM, ?_⟩
  obtain ⟨C, hC, hBound⟩ := exists_uniform_local_mass_offContourCauchyIntegral hγ hg
  refine ⟨‖c‖ₑ * C, ENNReal.mul_lt_top (enorm_lt_top) hC, fun p => ?_⟩
  simp_rw [enorm_mul]
  rw [lintegral_const_mul _ hM.enorm]
  exact mul_le_mul' le_rfl (hBound p)

private theorem actualDividedExteriorCauchy_local_mass {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (upper : Bool) (i j : Fin 2) :
    Measurable (actualDividedExteriorCauchy a ρ x upper i j) ∧
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ p : ℂ,
        (∫⁻ z in ball p 1, ‖actualDividedExteriorCauchy a ρ x upper i j z‖ₑ) ≤ C := by
  let γ (t : ℝ) := actualExteriorHolomorphicChart a upper (t : ℂ)
  let μ := (volume : Measure ℝ).restrict (Ici (a * ρ / 2))
  have hγ : Continuous γ := by unfold γ actualExteriorHolomorphicChart; fun_prop
  have hg : Integrable (actualExteriorAdditiveEntry a x upper i j) μ :=
    actual_divided_exterior_jump_integrableOn h.positiveScale
      (half_pos (mul_pos h.positiveScale h.positiveRadius)) hx hZero upper i j
  exact cauchy_scaled_local_mass hγ.measurable
    (hg.const_mul (actualExteriorDirection upper)) cauchyFactor⁻¹

private theorem actualDividedCauchyComponent_local_mass {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (i j : Fin 2) (k : Fin 5) :
    Measurable (actualDividedCauchyComponent a ρ x i j k) ∧
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ p : ℂ,
        (∫⁻ z in ball p 1, ‖actualDividedCauchyComponent a ρ x i j k z‖ₑ) ≤ C := by
  fin_cases k
  · exact cauchy_scaled_local_mass (saddleContour_continuous a).measurable
      (actual_divided_saddle_oriented_jump_integrable h.positiveScale hx hZero i j)
      cauchyFactor⁻¹
  · exact cauchy_scaled_local_mass continuous_ofReal.measurable
      (integrableOn_actualDividedPositiveSegmentJump h hx i j) cauchyFactor⁻¹
  · let γ := circleCauchyPoint (-2 * (a : ℂ)) (a * ρ)
    have hγ : Continuous γ := continuous_const.add (continuous_const.mul (map_continuous _))
    change Measurable (fun z => actualDividedCircleCauchy a ρ x i j z) ∧
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ p : ℂ,
        (∫⁻ z in ball p 1, ‖actualDividedCircleCauchy a ρ x i j z‖ₑ) ≤ C
    simpa only [one_mul, actualDividedCircleCauchy, physicalCircleCauchy, γ] using
      cauchy_scaled_local_mass hγ.measurable (integrable_actualDividedOrientedCircleJump h hx i j) 1
  · exact actualDividedExteriorCauchy_local_mass h hx hZero true i j
  · exact actualDividedExteriorCauchy_local_mass h hx hZero false i j

/-- The full actual Cauchy correction has uniform area mass on all unit disks. -/
theorem actualDividedCauchySum_uniform_local_mass {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (i j : Fin 2) :
    Measurable (actualDividedCauchySum a ρ x i j) ∧
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ p : ℂ,
        (∫⁻ z in ball p 1, ‖actualDividedCauchySum a ρ x i j z‖ₑ) ≤ C := by
  let f := actualDividedCauchyComponent a ρ x i j
  have hM (k : Fin 5) : Measurable (f k) :=
    (actualDividedCauchyComponent_local_mass h hx hZero i j k).1
  have hMass (k : Fin 5) := (actualDividedCauchyComponent_local_mass h hx hZero i j k).2
  choose C hC hB using hMass
  refine ⟨Finset.measurable_sum _ (fun k _ => hM k), ∑ k, C k, ?_, fun p => ?_⟩
  · exact ENNReal.sum_lt_top.mpr fun k _ => hC k
  change (∫⁻ z in ball p 1, ‖∑ k, f k z‖ₑ) ≤ ∑ k, C k
  calc
    _ ≤ ∫⁻ z in ball p 1, ∑ k, ‖f k z‖ₑ := lintegral_mono (fun z => enorm_sum_le _ (fun k => f k z))
    _ = ∑ k, ∫⁻ z in ball p 1, ‖f k z‖ₑ :=
      lintegral_finsetSum _ fun k _ => (hM k).enorm
    _ ≤ _ := Finset.sum_le_sum (fun k _ => hB k p)

end WP.Analysis.PainleveKapaevSaddleActual
