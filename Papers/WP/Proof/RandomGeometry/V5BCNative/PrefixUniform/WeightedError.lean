import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixUniform.TerminalDomination

/-! Own weighted coefficient-error estimate at actual terminal types, uniform
in every positive depth and allowing the remaining index to depend on the
whole prefix. No independence and no rate for a shrinking angle cutoff. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.NativePrefixUniform
open Common Common.Followup CompactCoefficient

theorem HTypeMeasure_ae_type : ∀ᵐ b ∂HTypeMeasure,b∈Ico (0 : ℝ) Real.pi := by
  rw [HTypeMeasure,ae_withDensity_iff measurable_H.ennreal_ofReal]
  exact (ae_restrict_mem measurableSet_Ico).mono (fun b hb _ => hb)

theorem prefix_terminal_ae_type (D : ℝ) (hD : ∀ h : ℕ, ∀ θ : SpineType,
    (prefixMeasure (h+1) θ.val).map (prefixTerminal θ.val (h+1))≤ENNReal.ofReal D • HTypeMeasure)
    (h : ℕ) (θ : SpineType) :
    ∀ᵐ p ∂prefixMeasure (h+1) θ.val,prefixTerminal θ.val (h+1) p∈Ico (0 : ℝ) Real.pi := by
  have hac := Measure.absolutelyContinuous_of_le_smul (hD h θ)
  exact (ae_map_iff (measurable_prefixTerminal θ.val (h+1)).aemeasurable measurableSet_Ico).mp
    (hac.ae_le HTypeMeasure_ae_type)

theorem normalized_coefficient_error_eq (N : ℕ) (θ : SpineType) :
    |normalizedTreeCoefficient N θ.val-1|=|scaledTreeCoefficient N θ.val-H θ.val|/H θ.val := by
  have hH := H_pos_valid θ
  rw [normalizedTreeCoefficient_eq_scaled_div,←div_self hH.ne',←sub_div,abs_div,abs_of_pos hH]

theorem weighted_random_index_error_bound : ∃ D : ℝ, 0<D ∧
    ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ h : ℕ, ∀ θ : SpineType,
      ∀ j : PrefixData (h+1)→ℕ,
        (∫⁻ p, {p | K≤j p}.indicator
          (fun p => ENNReal.ofReal |normalizedTreeCoefficient (j p) (prefixTerminal θ.val (h+1) p)-1|) p
          ∂prefixMeasure (h+1) θ.val)≤
            ENNReal.ofReal ε*(ENNReal.ofReal D*ENNReal.ofReal Real.pi) := by
  obtain ⟨D,hD,hdom⟩ := prefix_terminal_uniform_domination
  refine ⟨D,hD,?_⟩
  intro ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.mp (scaledTreeCoefficient_uniform_absolute ε hε)
  refine ⟨K,?_⟩
  intro h θ j
  calc
    _ ≤ ∫⁻ p,ENNReal.ofReal ε*(ENNReal.ofReal (H (prefixTerminal θ.val (h+1) p)))⁻¹
        ∂prefixMeasure (h+1) θ.val := by
      apply lintegral_mono_ae
      filter_upwards [prefix_terminal_ae_type D hdom h θ] with p hp
      by_cases hj : K≤j p
      · rw [indicator_of_mem (show p∈{p | K≤j p} from hj)]
        have he := hK (j p) hj (prefixTerminal θ.val (h+1) p) ⟨hp.1,hp.2.le⟩
        rw [normalized_coefficient_error_eq (j p) ⟨_,hp⟩]
        have hh := H_pos_valid ⟨_,hp⟩
        calc
          _ ≤ ENNReal.ofReal (ε/H (prefixTerminal θ.val (h+1) p)) :=
            ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right he.le hh.le)
          _ = _ := by rw [ENNReal.ofReal_div_of_pos hh,div_eq_mul_inv]
      · rw [indicator_of_notMem (show p∉{p | K≤j p} from hj)]
        exact zero_le
    _ = ENNReal.ofReal ε*∫⁻ p,(ENNReal.ofReal (H (prefixTerminal θ.val (h+1) p)))⁻¹
        ∂prefixMeasure (h+1) θ.val :=
      lintegral_const_mul _ ((measurable_H.comp (measurable_prefixTerminal θ.val (h+1))).ennreal_ofReal.inv)
    _ ≤ _ := mul_le_mul_of_nonneg_left (prefix_inverseH_bound D hdom h θ) (by positivity)

end WP.V5.Brownian.BC.NativePrefixUniform
