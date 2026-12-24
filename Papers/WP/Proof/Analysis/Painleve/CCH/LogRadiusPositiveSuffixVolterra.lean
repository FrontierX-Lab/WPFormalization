import Papers.WP.Proof.Analysis.Painleve.CCH.PositiveSuffixUniformGeometry

/-! Actual scaled field on a growing ball. No fixed-radius truncation of the
critical time displacement is imposed. -/
noncomputable section
namespace WP.Analysis.PainlevePositiveSuffix
open Complex Set Filter Metric MeasureTheory
open PainlevePositivePrefix PainleveCriticalSegment PainleveNativeElliptic PainleveNote9FullDomain
open scoped Topology

lemma suffix_ratio_bound {η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R)
    (i : Fin 3) {s x : ℂ} (hs : ‖s‖ ≤ 1 / 200) (hx : 400 * R / η + 1 ≤ ‖x‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {B : ℂ} (hB : ‖B‖ ≤ R) :
    ‖B / (x * suffixReferenceRoot i s t ^ 2)‖ ≤ η := by
  have hr := suffix_reference_norm_lower i hs ht
  have hrs : (1 / 400 : ℝ) ≤ ‖suffixReferenceRoot i s t‖ ^ 2 := by nlinarith
  have hxp : 0 < ‖x‖ := by
    have hh : 0 ≤ 400 * R / η := div_nonneg (by positivity) hη.le
    linarith
  have hm : R ≤ η * ‖x‖ / 400 := by
    have hh := (div_le_iff₀ hη).mp (show 400 * R / η ≤ ‖x‖ by linarith)
    nlinarith
  have hden : ‖x‖ / 400 ≤ ‖x‖ * ‖suffixReferenceRoot i s t‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hrs hxp.le]
  rw [norm_div, norm_mul, norm_pow]
  apply (div_le_iff₀ (by positivity : 0 < ‖x‖ * ‖suffixReferenceRoot i s t‖ ^ 2)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hden hη.le]

def uniformSuffixField (R : ℝ) (i : Fin 3) (s x : ℂ) :
    PrefixTime × PrefixStateBall R → PrefixState :=
  fun p => prefixNormalizedField (suffixVelocity i p.1) (suffixReferenceRoot i s p.1) x p.2

set_option maxHeartbeats 800000 in
-- Reuse the exact rational field estimates, supplying all tube and Lipschitz hypotheses.
lemma uniform_suffix_field {η₀ η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R)
    (hηcap : η ≤ η₀) (hηquarter : η ≤ 1 / 4)
    (hfactor : ∀ q : ℂ, ‖q‖ ≤ η₀ →
      (1 / 2 : ℝ) ≤ (prefixRootFactor q).re ∧ ‖prefixRootFactor q‖ ≤ 2)
    (i : Fin 3) {s x : ℂ} (hsH : s ∈ note9FullDomain) (hs : ‖s‖ ≤ 1 / 200)
    (hxQ : 400 * R / η + 1 ≤ ‖x‖) (hxM : 2000000 ≤ ‖x‖) (hxR : 2 * R ≤ ‖x‖) :
    Continuous (uniformSuffixField R i s x) ∧
      (∀ p, ‖uniformSuffixField R i s x p‖ ≤ 10000) ∧
      ∀ (t : PrefixTime) (a b : PrefixStateBall R),
        ‖uniformSuffixField R i s x (t, a) - uniformSuffixField R i s x (t, b)‖ ≤
          (1 / 2 : ℝ) * ‖(a : PrefixState) - (b : PrefixState)‖ := by
  have hxp : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxp
  have hcoord (a : PrefixStateBall R) (j : Fin 2) : ‖(a : PrefixState) j‖ ≤ R :=
    (norm_le_pi_norm (a : PrefixState) j).trans (by simpa only [mem_closedBall,
      dist_zero_right] using a.property)
  have hq (t : PrefixTime) (a : PrefixStateBall R) :
      ‖(a : PrefixState) 1 / (x * suffixReferenceRoot i s t ^ 2)‖ ≤ η :=
    suffix_ratio_bound hη (hR) i hs hxQ t.property (hcoord a 1)
  have hfac (t : PrefixTime) (a : PrefixStateBall R) :
      (1 / 2 : ℝ) ≤ (prefixRootFactor ((a : PrefixState) 1 /
        (x * suffixReferenceRoot i s t ^ 2))).re ∧
      ‖prefixRootFactor ((a : PrefixState) 1 / (x * suffixReferenceRoot i s t ^ 2))‖ ≤ 2 :=
    hfactor _ ((hq t a).trans (hηcap))
  have hvl (t : PrefixTime) (a : PrefixStateBall R) : (1 / 40 : ℝ) ≤
      ‖prefixAnchoredRoot (suffixReferenceRoot i s t) x ((a : PrefixState) 1)‖ := by
    have hh := prefixAnchoredRoot_norm_lower (hfac t a).1
    linarith [suffix_reference_norm_lower i hs t.property]
  have hvu (t : PrefixTime) (a : PrefixStateBall R) :
      ‖prefixAnchoredRoot (suffixReferenceRoot i s t) x ((a : PrefixState) 1)‖ ≤ 40 := by
    rw [prefixAnchoredRoot, norm_mul]
    nlinarith [mul_le_mul (suffixReferenceRoot_norm_upper i hs t.property) (hfac t a).2
      (norm_nonneg _) (by norm_num : 0 ≤ (20 : ℝ))]
  have hw (a : PrefixStateBall R) : ‖(1 + (a : PrefixState) 0 / x)⁻¹‖ ≤ 2 :=
    (prefix_normalized_inverse_norm hxp (hcoord a 0) hxR).2
  have hcont : Continuous (uniformSuffixField R i s x) := by
    have hr : Continuous (fun p : PrefixTime × PrefixStateBall R =>
        suffixReferenceRoot i s p.1) :=
      (suffixReferenceRoot_time_continuous i hsH).comp continuous_fst
    have ha (j : Fin 2) : Continuous (fun p : PrefixTime × PrefixStateBall R =>
        (p.2 : PrefixState) j) := (continuous_apply j).comp
      (continuous_subtype_val.comp continuous_snd)
    have hrn (p : PrefixTime × PrefixStateBall R) : suffixReferenceRoot i s p.1 ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
        (suffix_reference_norm_lower i hs p.1.property))
    have hratio : Continuous (fun p : PrefixTime × PrefixStateBall R =>
        (p.2 : PrefixState) 1 / (x * suffixReferenceRoot i s p.1 ^ 2)) :=
      (ha 1).div (continuous_const.mul (hr.pow 2))
        (fun p => mul_ne_zero hx0 (pow_ne_zero 2 (hrn p)))
    have hsqrt : Continuous (fun p : PrefixTime × PrefixStateBall R =>
        prefixRootFactor ((p.2 : PrefixState) 1 / (x * suffixReferenceRoot i s p.1 ^ 2))) := by
      apply continuous_iff_continuousAt.mpr
      intro p
      have hreal : 0 < (1 + (p.2 : PrefixState) 1 /
          (x * suffixReferenceRoot i s p.1 ^ 2)).re := by
        have hh := (abs_le.mp (Complex.abs_re_le_norm ((p.2 : PrefixState) 1 /
          (x * suffixReferenceRoot i s p.1 ^ 2)))).1
        have hcap : η ≤ 1 / 4 := hηquarter
        simp only [Complex.add_re, Complex.one_re]
        linarith [hq p.1 p.2]
      exact (Complex.continuousAt_sqrt (Or.inl hreal.le)).comp
        (f := fun p : PrefixTime × PrefixStateBall R => 1 + (p.2 : PrefixState) 1 /
          (x * suffixReferenceRoot i s p.1 ^ 2)) (continuous_const.add hratio).continuousAt
    have hV : Continuous (fun p : PrefixTime × PrefixStateBall R =>
        prefixAnchoredRoot (suffixReferenceRoot i s p.1) x ((p.2 : PrefixState) 1)) := hr.mul hsqrt
    have hVn (p : PrefixTime × PrefixStateBall R) :
        prefixAnchoredRoot (suffixReferenceRoot i s p.1) x ((p.2 : PrefixState) 1) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hvl p.1 p.2))
    have hW : Continuous (fun p : PrefixTime × PrefixStateBall R =>
        (1 + (p.2 : PrefixState) 0 / x)⁻¹) :=
      (continuous_const.add ((ha 0).div_const x)).inv₀ (fun p => norm_pos_iff.mp
        (lt_of_lt_of_le (by norm_num) (prefix_normalized_inverse_norm hxp (hcoord p.2 0) hxR).1))
    have hγ : Continuous (fun p : PrefixTime × PrefixStateBall R => suffixVelocity i p.1) :=
      (suffixVelocity_continuous i).comp (continuous_subtype_val.comp continuous_fst)
    apply continuous_pi
    intro j
    fin_cases j
    · exact hγ.mul (hV.inv₀ hVn)
    · exact hγ.mul (((continuous_const.mul hV).mul hW).add
        ((continuous_const.mul continuous_const).mul (hW.pow 4)))
  refine ⟨hcont, ?_, ?_⟩
  · intro p
    exact prefixNormalizedField_norm p.2 (suffixVelocity_norm_upper i p.1)
      (by linarith) (hvl p.1 p.2) (hvu p.1 p.2) (hw p.2)
  · intro t a b
    have hdB : ‖(a : PrefixState) 1 - (b : PrefixState) 1‖ ≤
        ‖(a : PrefixState) - (b : PrefixState)‖ :=
      norm_le_pi_norm ((a : PrefixState) - (b : PrefixState)) 1
    have hdA : ‖(a : PrefixState) 0 - (b : PrefixState) 0‖ ≤
        ‖(a : PrefixState) - (b : PrefixState)‖ :=
      norm_le_pi_norm ((a : PrefixState) - (b : PrefixState)) 0
    have hr := suffix_reference_norm_lower i hs t.property
    have hrn : suffixReferenceRoot i s t ≠ 0 := norm_pos_iff.mp (by linarith)
    have hVD : ‖prefixAnchoredRoot (suffixReferenceRoot i s t) x ((a : PrefixState) 1) -
        prefixAnchoredRoot (suffixReferenceRoot i s t) x ((b : PrefixState) 1)‖ ≤
        (20 / ‖x‖) * ‖(a : PrefixState) - (b : PrefixState)‖ := by
      apply (prefixAnchoredRoot_lipschitz hrn hx0 (hfac t a).1 (hfac t b).1).trans
      apply (div_le_iff₀ (mul_pos hxp (norm_pos_iff.mpr hrn))).mpr
      have hp : ‖(a : PrefixState) - (b : PrefixState)‖ ≤
          20 * ‖(a : PrefixState) - (b : PrefixState)‖ * ‖suffixReferenceRoot i s t‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hr
          (norm_nonneg ((a : PrefixState) - (b : PrefixState)))]
      have he : ((20 / ‖x‖) * ‖(a : PrefixState) - (b : PrefixState)‖) *
          (‖x‖ * ‖suffixReferenceRoot i s t‖) =
          20 * ‖(a : PrefixState) - (b : PrefixState)‖ * ‖suffixReferenceRoot i s t‖ := by
        field_simp
      rw [he]
      exact hdB.trans hp
    have hWD := prefix_normalized_inverse_difference hxp (hcoord a 0) (hcoord b 0) hxR hdA
    change ‖prefixNormalizedField _ _ _ _ - prefixNormalizedField _ _ _ _‖ ≤ _
    rw [prefixNormalizedField_pair, prefixNormalizedField_pair]
    apply (prefixPairField_sub_norm (suffixVelocity_norm_upper i t) (by linarith)
      (hvl t a) (hvl t b) (hvu t b) (hw a) (hw b) (norm_nonneg _) hVD hWD).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (div_le_iff₀ hxp).mpr
    linarith

def suffixRadius (ρ : ℝ) : ℝ := criticalTimeConstant * criticalLogRadius ρ + 100000

lemma suffixRadius_nonneg {ρ : ℝ} (hρ : 1 ≤ ρ) : 0 ≤ suffixRadius ρ := by
  have hl : 0 ≤ Real.log ρ := Real.log_nonneg hρ
  norm_num [suffixRadius, criticalTimeConstant, criticalLogRadius]
  positivity

lemma suffixRadius_div_tendsto : Tendsto (fun ρ : ℝ => suffixRadius ρ / ρ) atTop (𝓝 0) := by
  have hlog : Tendsto (fun ρ : ℝ => Real.log ρ / ρ) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hunit : Tendsto (fun ρ : ℝ => 1 / ρ + Real.log ρ / ρ) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div, zero_add] using hinv.add hlog
  have he := (hunit.const_mul criticalTimeConstant).add (hinv.const_mul 100000)
  simpa only [mul_zero, add_zero] using he.congr (fun ρ => by
    dsimp [suffixRadius, criticalLogRadius]
    ring)

/-- The growing radius is still o(x), so Banach hypotheses are all genuinely supplied. -/
theorem exists_log_suffix_field : ∃ T : ℝ, 0 < T ∧ ∀ (i : Fin 3) (s x : ℂ),
    s ∈ note9FullDomain → ‖s‖ ≤ 1 / 200 → T ≤ ‖x‖ →
    Continuous (uniformSuffixField (suffixRadius ‖x‖) i s x) ∧
      (∀ p, ‖uniformSuffixField (suffixRadius ‖x‖) i s x p‖ ≤ 10000) ∧
      (∀ (t : PrefixTime) (a b : PrefixStateBall (suffixRadius ‖x‖)),
        ‖uniformSuffixField (suffixRadius ‖x‖) i s x (t, a) -
          uniformSuffixField (suffixRadius ‖x‖) i s x (t, b)‖ ≤
            (1 / 2 : ℝ) * ‖(a : PrefixState) - (b : PrefixState)‖) ∧
      2 * suffixRadius ‖x‖ ≤ ‖x‖ ∧
      suffixRadius ‖x‖ ≤ ‖x‖ / 4 ∧ 2000000 ≤ ‖x‖ := by
  obtain ⟨η₀, hη₀, hfactor⟩ := exists_prefix_factor_disk
  let η := min η₀ (1 / 4 : ℝ)
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  have hsmall : ∀ᶠ ρ : ℝ in atTop, suffixRadius ρ / ρ < min (η / 800) (1 / 4) :=
    suffixRadius_div_tendsto.eventually_lt_const (lt_min (by positivity) (by norm_num))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hsmall
  let T := max T₀ 2000000
  refine ⟨T, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2000000) (le_max_right _ _), ?_⟩
  intro i s x hsH hs hx
  have hM : 2000000 ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hp : 0 < ‖x‖ := by linarith
  have hh := hT₀ ‖x‖ ((le_max_left _ _).trans hx)
  have hq := (div_lt_iff₀ hp).mp (lt_of_lt_of_le hh (min_le_left _ _))
  have hR := (div_lt_iff₀ hp).mp (lt_of_lt_of_le hh (min_le_right _ _))
  have hQ : 400 * suffixRadius ‖x‖ / η + 1 ≤ ‖x‖ := by
    have hε : 400 * suffixRadius ‖x‖ < η * ‖x‖ / 2 := by nlinarith
    have hz := (div_lt_iff₀ hη).mpr (show 400 * suffixRadius ‖x‖ < ‖x‖ / 2 * η by nlinarith)
    linarith
  have hr : 2 * suffixRadius ‖x‖ ≤ ‖x‖ := by linarith
  obtain ⟨hc, hb, hLip⟩ := uniform_suffix_field hη (suffixRadius_nonneg (by linarith))
    (min_le_left _ _) (min_le_right _ _) hfactor i hsH hs hQ hM hr
  exact ⟨hc, hb, hLip, hr, by linarith, hM⟩

/-- A complete BCF Banach solution; no self-map or contraction premise remains. -/
theorem exists_log_suffix_flow : ∃ T : ℝ, 0 < T ∧ ∀ (i : Fin 3) (s x : ℂ),
    s ∈ note9FullDomain → ‖s‖ ≤ 1 / 200 → T ≤ ‖x‖ →
    ∀ b : PrefixState, ‖b‖ + 10000 ≤ suffixRadius ‖x‖ →
      ∃ f : PrefixSpace, ∃ hf : ‖f‖ ≤ suffixRadius ‖x‖,
        ‖f‖ ≤ ‖b‖ + 10000 ∧ f ⟨0, by norm_num⟩ = b ∧
        (∀ t : PrefixTime, f t = b + ∫ u in (0 : ℝ)..(t : ℝ),
          prefixRestrictedField (uniformSuffixField (suffixRadius ‖x‖) i s x) f hf u) ∧
        (∀ t : PrefixTime, HasDerivWithinAt (fun u : ℝ => f (prefixProjection u))
          (uniformSuffixField (suffixRadius ‖x‖) i s x (t, prefixStateLift f hf t))
          (Icc (0 : ℝ) 1) t) ∧
        2 * suffixRadius ‖x‖ ≤ ‖x‖ ∧ suffixRadius ‖x‖ ≤ ‖x‖ / 4 ∧ 2000000 ≤ ‖x‖ := by
  obtain ⟨T, hT, hfield⟩ := exists_log_suffix_field
  refine ⟨T, hT, ?_⟩
  intro i s x hsH hs hx b hb
  obtain ⟨hc, hn, hLip, hr, hq, hM⟩ := hfield i s x hsH hs hx
  obtain ⟨f, hf, hfn, hf0, hi, hd⟩ := exists_prefix_piece_flow
    (uniformSuffixField (suffixRadius ‖x‖) i s x) hc (by norm_num) hn hLip b hb
  exact ⟨f, hf, hfn, hf0, hi, hd, hr, hq, hM⟩

/-- Uniform anchored-root bounds on the same logarithmic ball, including a real cut margin. -/
theorem exists_log_suffix_tube : ∃ T : ℝ, 0 < T ∧ ∀ (i : Fin 3) (s x : ℂ),
    ‖s‖ ≤ 1 / 200 → T ≤ ‖x‖ → ∀ t ∈ Icc (0 : ℝ) 1, ∀ B : ℂ,
      ‖B‖ ≤ suffixRadius ‖x‖ →
        (1 / 40 : ℝ) ≤ ‖prefixAnchoredRoot (suffixReferenceRoot i s t) x B‖ ∧
        ‖prefixAnchoredRoot (suffixReferenceRoot i s t) x B‖ ≤ 40 ∧
        ‖B / (x * suffixReferenceRoot i s t ^ 2)‖ ≤ 1 / 4 := by
  obtain ⟨η₀, hη₀, hfactor⟩ := exists_prefix_factor_disk
  let η := min η₀ (1 / 4 : ℝ)
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  have he : ∀ᶠ ρ : ℝ in atTop, suffixRadius ρ / ρ < η / 800 :=
    suffixRadius_div_tendsto.eventually_lt_const (by positivity)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp he
  refine ⟨max T₀ 2000000, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2000000)
    (le_max_right _ _), ?_⟩
  intro i s x hs hx t ht B hB
  have hm : 2000000 ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hp : 0 < ‖x‖ := by linarith
  have hq := (div_lt_iff₀ hp).mp (hT₀ ‖x‖ ((le_max_left _ _).trans hx))
  have hQ : 400 * suffixRadius ‖x‖ / η + 1 ≤ ‖x‖ := by
    have hz := (div_lt_iff₀ hη).mpr
      (show 400 * suffixRadius ‖x‖ < ‖x‖ / 2 * η by nlinarith)
    linarith
  have hratio := suffix_ratio_bound hη (suffixRadius_nonneg (by linarith)) i hs hQ ht hB
  have hf := hfactor _ (hratio.trans (min_le_left _ _))
  refine ⟨?_, ?_, hratio.trans (min_le_right _ _)⟩
  · have hh := prefixAnchoredRoot_norm_lower hf.1
    linarith [suffix_reference_norm_lower i hs ht]
  · rw [prefixAnchoredRoot, norm_mul]
    nlinarith [mul_le_mul (suffixReferenceRoot_norm_upper i hs ht) hf.2
      (norm_nonneg _) (by norm_num : 0 ≤ (20 : ℝ))]

end WP.Analysis.PainlevePositiveSuffix
