import Papers.WP.Proof.Spectral.Huang.Sublinear.FixedCarrierMarkedCount
import Papers.WP.Proof.Local.ActualSourceCuspLabels

/-! Fixed-type marked carriers on the original WP source with the total
physical cut-length restriction used in the fixed-energy deletion argument. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.CarrierCount

open MeasureTheory Filter WP.External WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift
open WP.V5.Spectral
open WP.Geometry.HyperbolicCusps
open scoped Classical ENNReal BigOperators Asymptotics _root_.Topology

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (hcA : CompleteAmbient A) {SB : SourceBundle A hcA}
  (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

private def fixedCarrierSourceLabels {g n : ℕ} (hg : WP.Stable g n) :
    ∀ X : G.Moduli g n (fun _ => 0),
      Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group :=
  Classical.choose (WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels A hcA W0 g n hg)

private theorem fixedCarrierSourceLabels_agree {g n : ℕ} (hg : WP.Stable g n) :
    SourceLabelsAgree A hcA (fixedCarrierSourceLabels A hcA W0 hg) W0 hg :=
  Classical.choose_spec (WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels A hcA W0 g n hg)

/-- The factorial-normalized native fixed-type marked count at a bound on
the sum of its physical cut lengths, with canonical original WP cusp labels. -/
def originalFixedTypeLengthCount {g n : ℕ} (hg : WP.Stable g n) (h a k : ℕ) (L : ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ r ∈ Finset.Icc 1 k, (r.factorial : ℝ≥0∞)⁻¹ *
    ∑' sigma : Window (A.model g n X) r L,
      if (∑ e, (A.model g n X).curves.length (sigma.val e)) ≤ L then
        ((fixedTypeRoots (descriptor (A.model g n X) (hcA g n X)
          (chosenSourceLift (A.model g n X).surface)
          (fixedCarrierSourceLabels A hcA W0 hg X) sigma) h a k).card : ℝ≥0∞)
      else 0

private theorem originalFixedTypeLengthCount_as_orbit_sum {g n : ℕ} (hg : WP.Stable g n)
    (h a k : ℕ) (L : ℝ) (X : G.Moduli g n (fun _ => 0)) :
    originalFixedTypeLengthCount A hcA W0 hg h a k L X =
      ∑ r ∈ Finset.Icc 1 k, (r.factorial : ℝ≥0∞)⁻¹ *
        ∑ o : T.Orbit g n r, actualOrderedFixedTypeLengthCount A hcA (T.cut o) L
          (fixedCarrierSourceLabels A hcA W0 hg) h a k X := by
  unfold originalFixedTypeLengthCount
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  rw [WP.V5.OuterSigned.actual_window_catalogue_partition A T hcA X
    (fixedCarrierSourceLabels A hcA W0 hg X)]
  apply Finset.sum_congr rfl
  intro o _
  unfold actualOrderedFixedTypeLengthCount
  apply tsum_congr
  intro sigma
  by_cases hL : (∑ e, (A.model g n X).curves.length (sigma.val e)) ≤ L
  · simp [hL]
  · simp [hL]

private theorem originalFixedTypeLengthCount_le {g n : ℕ} (hg : WP.Stable g n)
    (h a k : ℕ) (L : ℝ) (X : G.Moduli g n (fun _ => 0)) :
    originalFixedTypeLengthCount A hcA W0 hg h a k L X ≤
      actualFixedTypeMarkedCount A T hcA (fixedCarrierSourceLabels A hcA W0 hg) h a k L X := by
  rw [originalFixedTypeLengthCount_as_orbit_sum A T hcA W0 hg]
  unfold actualFixedTypeMarkedCount
  exact Finset.sum_le_sum fun _ _ => mul_le_mul' le_rfl
    (Finset.sum_le_sum fun _ _ => actual_ordered_fixed_type_length_count_le A hcA _ L _ h a k X)

include T S0 in
theorem original_fixed_type_length_count_measurable {g n : ℕ} (hg : WP.Stable g n)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (h a k : ℕ) (L : ℝ) :
    Measurable (originalFixedTypeLengthCount A hcA W0 hg h a k L) := by
  rw [funext (originalFixedTypeLengthCount_as_orbit_sum A T hcA W0 hg h a k L)]
  apply Finset.measurable_sum
  intro r _
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro o _
  exact (actual_ordered_fixed_type_length_count_wp_integral A hcA (T.cut o) L
    (fixedCarrierSourceLabels A hcA W0 hg) W0 S0 (T.cut_stable o) h a k hg
    (fixedCarrierSourceLabels_agree A hcA W0 hg) h11 h20 (T.cut_connected o) (T.cut_euler o)).1

include T S0 in
/-- The (S.12) expectation bound on the total-length-restricted marked
count, uniform in ambient genus and cusp count. -/
theorem sublinear_original_fixed_type_length_count_bound {h a k : ℕ}
    (hs : WP.Stable h (a + k)) (hm : 1 ≤ carrierComplexity h a k)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ (C K : ℝ) (n₀ : ℕ), 4 ≤ C ∧ 0 ≤ K ∧ 2 ≤ n₀ ∧
      ∀ (g n : ℕ) (hg : WP.Stable g n), n₀ ≤ n →
        let m := carrierComplexity h a k
        C * ((n + (m + m) ^ 2 : ℕ) : ℝ) ≤ g →
        (∫⁻ X, originalFixedTypeLengthCount A hcA W0 hg h a k L X ∂wpProbability G g n) ≤
          ENNReal.ofReal (K * (((n : ℝ) ^ 2 / g) * ((n : ℝ) / g) ^ (m - 1))) := by
  obtain ⟨C, K, n₀, hC, hK, hn₀, hb⟩ :=
    sublinear_fixed_type_marked_expected_count_bound_at_original_lift A T hcA W0 S0 hs hm L hL
  refine ⟨C, K, n₀, hC, hK, hn₀, ?_⟩
  intro g n hg hn
  dsimp only
  intro hBudget
  exact (lintegral_mono (originalFixedTypeLengthCount_le A T hcA W0 hg h a k L)).trans
    (hb g n hg (fixedCarrierSourceLabels A hcA W0 hg) (fixedCarrierSourceLabels_agree A hcA W0 hg)
      hn hBudget)

include T S0 in
/-- A fixed marked carrier of complexity at least two has mean little-o
of the microscopic scale under the paper's physical total-length cutoff. -/
theorem sublinear_original_fixed_type_length_count_isLittleO
    {ι : Type*} {l : Filter ι} (g n : ι → ℕ)
    (hg : Tendsto g l atTop) (hn : Tendsto n l atTop)
    (hd : Tendsto (fun i => (n i : ℝ) / (g i : ℝ)) l (𝓝 0))
    (hst : ∀ i, WP.Stable (g i) (n i))
    {h a k : ℕ} (hs : WP.Stable h (a + k)) (hm : 2 ≤ carrierComplexity h a k)
    (L : ℝ) (hL : 0 ≤ L) :
    (∀ᶠ i in l, (∫⁻ X, originalFixedTypeLengthCount A hcA W0 (hst i) h a k L X
      ∂wpProbability G (g i) (n i)) ≠ ∞) ∧
    ((fun i => (∫⁻ X, originalFixedTypeLengthCount A hcA W0 (hst i) h a k L X
      ∂wpProbability G (g i) (n i)).toReal) =o[l]
        (fun i => (n i : ℝ) ^ 2 / (g i : ℝ))) := by
  let m := carrierComplexity h a k
  let s (i : ι) := ((n i : ℝ) ^ 2 / g i) * ((n i : ℝ) / g i) ^ (m - 1)
  let mean (i : ι) := ∫⁻ X, originalFixedTypeLengthCount A hcA W0 (hst i) h a k L X
    ∂wpProbability G (g i) (n i)
  obtain ⟨C, K, n₀, hC, hK, _, hb⟩ :=
    sublinear_original_fixed_type_length_count_bound A T hcA W0 S0 hs (by omega) L hL
  have hbound : ∀ᶠ i in l, mean i ≤ ENNReal.ofReal (K * s i) := by
    filter_upwards [eventually_fixed_carrier_budget g n hg hd C (by linarith) ((m + m) ^ 2),
      hn.eventually (eventually_ge_atTop n₀)] with i hgi hni
    exact hb (g i) (n i) (hst i) hni hgi
  have hFinite : ∀ᶠ i in l, mean i ≠ ∞ :=
    hbound.mono fun _ hi => ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
  refine ⟨hFinite, ?_⟩
  have hbig : (fun i => (mean i).toReal) =O[l] s := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [hbound, hFinite] with i hi hfin
    have hsi : 0 ≤ s i := by positivity
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hsi,
      ← ENNReal.toReal_ofReal (mul_nonneg hK hsi)]
    exact (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 hi
  exact hbig.trans_isLittleO
    (WP.V5.RootFunctional.sublinear_fixed_carrier_scale_isLittleO g n m hm hd)

end WP.V5.Stage1.CarrierCount
