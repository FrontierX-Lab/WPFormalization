import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartDomination.Density

/-! The actual fixed-angle comparison, on precisely the existing subtype
kernel and invariant measure. No full-trajectory weak-limit is inferred. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.FixedStartDomination
open Common SpineKernel NativePrefixUniform

lemma transition_measure_upper_of_density (C : ℝ) (hC : 0 < C)
    (hpoint : ∀ θ b : SpineType, spineTransitionDensity θ.val b.val ≤
      (C/H θ.val)*stationaryTypeDensity b.val) (θ : SpineType) :
    spineTransitionMeasure θ ≤ ENNReal.ofReal (C/H θ.val) • stationaryTypeMeasure := by
  unfold spineTransitionMeasure stationaryTypeMeasure
  rw [← withDensity_smul' (μ := volume.restrict (Ico (0 : ℝ) Real.pi))
    (ENNReal.ofReal (C/H θ.val)) (fun b => ENNReal.ofReal (stationaryTypeDensity b))
    ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Ico] with b hb
  change ENNReal.ofReal (spineTransitionDensity θ.val b) ≤
    ENNReal.ofReal (C/H θ.val)*ENNReal.ofReal (stationaryTypeDensity b)
  rw [← ENNReal.ofReal_mul (div_nonneg hC.le (H_pos_valid θ).le)]
  exact ENNReal.ofReal_le_ofReal (hpoint θ ⟨b,hb⟩)

/-- One global finite constant, with the explicit fixed-initial-angle factor.
The SAME actual kernel/law are compared, including theta=0. -/
theorem actualSpineKernel_fixed_start_dominated : ∃ C : ℝ, 0 < C ∧
    ∀ θ : SpineType,
      actualSpineKernel θ ≤ ENNReal.ofReal (C/H θ.val) • actualStationaryMeasure := by
  obtain ⟨C,hC,hpoint⟩ := actual_transition_density_stationary_upper
  refine ⟨C,hC,?_⟩
  intro θ
  have h := transition_measure_upper_of_density C hC hpoint θ
  apply Measure.le_iff.mpr
  intro A _hA
  rw [actualSpineKernel_apply_set,Measure.smul_apply,smul_eq_mul,actualStationaryMeasure_apply]
  exact h ((Subtype.val : SpineType → ℝ) '' A)

theorem actualSpineKernel_fixed_start_absolutelyContinuous (θ : SpineType) :
    actualSpineKernel θ ≪ actualStationaryMeasure := by
  obtain ⟨_C,_hC,h⟩ := actualSpineKernel_fixed_start_dominated
  exact Measure.absolutelyContinuous_of_le_smul (h θ)

end WP.V5.Brownian.BC.FixedStartDomination
