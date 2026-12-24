import Papers.WP.Proof.Analysis.Painleve.CCH.CompactPositiveLiftGeometry

/-! The original scaled forced field on one common compact-parameter ball. -/
noncomputable section
namespace WP.Analysis.PainleveCompactReturn
open Complex Set Filter Metric MeasureTheory
open PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveNativeElliptic PainleveNote9FullDomain
open scoped Topology

def compactFieldBound (a : ℝ) : ℝ := 20000 / a
def compactFieldLip (a : ℝ) : ℝ := 120 / a ^ 3 + 120 / a + 20000

def compactBallField (R : ℝ) (i : Fin 7) (s x : ℂ) :
    PrefixTime × PrefixStateBall R → PrefixState :=
  fun p => prefixNormalizedField (positivePieceVelocity i p.1) (positivePieceRoot i s p.1) x p.2

lemma compact_pair_norm {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {v x V W : ℂ} (hv : ‖v‖ ≤ 30) (hx : 1 ≤ ‖x‖)
    (hVl : a / 2 ≤ ‖V‖) (hVu : ‖V‖ ≤ 40) (hW : ‖W‖ ≤ 2) :
    ‖prefixPairField v x V W‖ ≤ compactFieldBound a := by
  have hVp : 0 < ‖V‖ := lt_of_lt_of_le (by positivity) hVl
  have hXi : ‖x⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact (inv_le_one₀ (by linarith : 0 < ‖x‖)).mpr hx
  have hMb : 20000 ≤ compactFieldBound a := by
    unfold compactFieldBound
    exact (le_div_iff₀ ha).mpr (by nlinarith)
  apply (pi_norm_le_iff_of_nonneg (by unfold compactFieldBound; positivity)).mpr
  intro j
  fin_cases j
  · change ‖v * V⁻¹‖ ≤ _
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    apply (div_le_iff₀ hVp).mpr
    have hm := mul_le_mul_of_nonneg_left hVl
      (show 0 ≤ compactFieldBound a by unfold compactFieldBound; positivity)
    have he : compactFieldBound a * (a / 2) = 10000 := by
      unfold compactFieldBound
      field_simp
      norm_num
    rw [he] at hm
    linarith
  · change ‖v * (-2 * V * W + (784 / 625 : ℂ) * x⁻¹ ^ 3 * W ^ 4)‖ ≤ _
    rw [norm_mul]
    have hb : ‖-2 * V * W + (784 / 625 : ℂ) * x⁻¹ ^ 3 * W ^ 4‖ ≤ 192 := by
      calc
        _ ≤ ‖-2 * V * W‖ + ‖(784 / 625 : ℂ) * x⁻¹ ^ 3 * W ^ 4‖ := norm_add_le _ _
        _ = 2 * ‖V‖ * ‖W‖ + (784 / 625 : ℝ) * ‖x⁻¹‖ ^ 3 * ‖W‖ ^ 4 := by
          simp only [norm_mul, norm_pow]
          norm_num
        _ ≤ 2 * 40 * 2 + 2 * 1 ^ 3 * 2 ^ 4 := by
          have hfrac : (784 / 625 : ℝ) ≤ 2 := by norm_num
          gcongr
        _ = 192 := by norm_num
    nlinarith [mul_le_mul hv hb (norm_nonneg _) (by norm_num : 0 ≤ (30 : ℝ))]

lemma compact_reciprocal_difference {a : ℝ} (ha : 0 < a) {V U : ℂ}
    (hV : a / 2 ≤ ‖V‖) (hU : a / 2 ≤ ‖U‖) :
    ‖V⁻¹ - U⁻¹‖ ≤ (4 / a ^ 2) * ‖V - U‖ := by
  have hv : 0 < ‖V‖ := lt_of_lt_of_le (by positivity) hV
  have hu : 0 < ‖U‖ := lt_of_lt_of_le (by positivity) hU
  rw [reciprocal_norm_difference (norm_pos_iff.mp hv) (norm_pos_iff.mp hu)]
  have hp : a ^ 2 / 4 ≤ ‖V‖ * ‖U‖ := by
    nlinarith [mul_le_mul hV hU (by positivity : 0 ≤ a / 2) (norm_nonneg V)]
  apply (div_le_iff₀ (mul_pos hv hu)).mpr
  have hh := mul_le_mul_of_nonneg_left hp (norm_nonneg (V - U))
  have he : ((4 / a ^ 2) * ‖V - U‖) * (a ^ 2 / 4) = ‖V - U‖ := by field_simp
  calc
    _ = ((4 / a ^ 2) * ‖V - U‖) * (a ^ 2 / 4) := he.symm
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
-- The same pair field is estimated with an arbitrary positive compact root gap.
lemma compact_pair_difference {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    {v x V U W Z : ℂ} (hv : ‖v‖ ≤ 30) (hx : 1 ≤ ‖x‖)
    (hV : a / 2 ≤ ‖V‖) (hU : a / 2 ≤ ‖U‖) (hUu : ‖U‖ ≤ 40)
    (hW : ‖W‖ ≤ 2) (hZ : ‖Z‖ ≤ 2)
    (hVD : ‖V - U‖ ≤ d / (‖x‖ * a)) (hWD : ‖W - Z‖ ≤ (4 / ‖x‖) * d) :
    ‖prefixPairField v x V W - prefixPairField v x U Z‖ ≤
      (compactFieldLip a / ‖x‖) * d := by
  have hxp : 0 < ‖x‖ := by linarith
  have hXi : ‖x⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact (inv_le_one₀ hxp).mpr hx
  have hprod : ‖V * W - U * Z‖ ≤ (2 / a + 160) / ‖x‖ * d := by
    calc
      _ = ‖(V - U) * W + U * (W - Z)‖ := by congr 1; ring
      _ ≤ ‖V - U‖ * ‖W‖ + ‖U‖ * ‖W - Z‖ := by
        simpa only [norm_mul] using norm_add_le ((V - U) * W) (U * (W - Z))
      _ ≤ (d / (‖x‖ * a)) * 2 + 40 * ((4 / ‖x‖) * d) := by gcongr
      _ = _ := by field_simp; ring
  have hpow : ‖W ^ 4 - Z ^ 4‖ ≤ (128 / ‖x‖) * d := by
    apply (norm_pow_four_sub_le (by norm_num) hW hZ).trans
    calc
      _ ≤ 4 * (2 : ℝ) ^ 3 * ((4 / ‖x‖) * d) := by gcongr
      _ = _ := by ring
  have hL0 : 120 / a ^ 3 ≤ compactFieldLip a := by
    unfold compactFieldLip
    have hpos : 0 ≤ 120 / a := by positivity
    linarith
  have hL1 : 120 / a + 17280 ≤ compactFieldLip a := by
    unfold compactFieldLip
    have hpos : 0 ≤ 120 / a ^ 3 := by positivity
    linarith
  apply (pi_norm_le_iff_of_nonneg (by unfold compactFieldLip; positivity)).mpr
  intro j
  fin_cases j
  · change ‖v * V⁻¹ - v * U⁻¹‖ ≤ _
    rw [← mul_sub, norm_mul]
    calc
      _ ≤ 30 * ((4 / a ^ 2) * ‖V - U‖) :=
        mul_le_mul hv (compact_reciprocal_difference ha hV hU) (norm_nonneg _) (by norm_num)
      _ ≤ 30 * ((4 / a ^ 2) * (d / (‖x‖ * a))) := by gcongr
      _ = (120 / a ^ 3) / ‖x‖ * d := by field_simp; ring
      _ ≤ _ := by gcongr
  · change ‖v * (-2 * V * W + (784 / 625 : ℂ) * x⁻¹ ^ 3 * W ^ 4) -
      v * (-2 * U * Z + (784 / 625 : ℂ) * x⁻¹ ^ 3 * Z ^ 4)‖ ≤ _
    have he : v * (-2 * V * W + (784 / 625 : ℂ) * x⁻¹ ^ 3 * W ^ 4) -
        v * (-2 * U * Z + (784 / 625 : ℂ) * x⁻¹ ^ 3 * Z ^ 4) =
      v * (-2 * (V * W - U * Z) + (784 / 625 : ℂ) * x⁻¹ ^ 3 * (W ^ 4 - Z ^ 4)) := by ring
    rw [he, norm_mul]
    have hb : ‖-2 * (V * W - U * Z) + (784 / 625 : ℂ) * x⁻¹ ^ 3 * (W ^ 4 - Z ^ 4)‖ ≤
        (4 / a + 576) / ‖x‖ * d := by
      calc
        _ ≤ ‖-2 * (V * W - U * Z)‖ +
            ‖(784 / 625 : ℂ) * x⁻¹ ^ 3 * (W ^ 4 - Z ^ 4)‖ := norm_add_le _ _
        _ = 2 * ‖V * W - U * Z‖ +
            (784 / 625 : ℝ) * ‖x⁻¹‖ ^ 3 * ‖W ^ 4 - Z ^ 4‖ := by
          simp only [norm_mul, norm_pow]
          norm_num
        _ ≤ 2 * (((2 / a + 160) / ‖x‖) * d) + 2 * 1 ^ 3 * ((128 / ‖x‖) * d) := by
          have hf : (784 / 625 : ℝ) ≤ 2 := by norm_num
          gcongr
        _ = _ := by field_simp; ring
    calc
      _ ≤ 30 * (((4 / a + 576) / ‖x‖) * d) := mul_le_mul hv hb (norm_nonneg _) (by norm_num)
      _ = (120 / a + 17280) / ‖x‖ * d := by ring
      _ ≤ _ := by gcongr



lemma compact_ratio_bound {a η R : ℝ} (ha : 0 < a) (hη : 0 < η)
    {r x B : ℂ} (hr : a ≤ ‖r‖) (hR : 0 ≤ R)
    (hx : R / (η * a ^ 2) + 1 ≤ ‖x‖) (hB : ‖B‖ ≤ R) :
    ‖B / (x * r ^ 2)‖ ≤ η := by
  have hxp : 0 < ‖x‖ := by
    have hq : 0 ≤ R / (η * a ^ 2) := by positivity
    linarith
  have hrp : 0 < ‖r‖ := ha.trans_le hr
  have hh := (div_le_iff₀ (by positivity : 0 < η * a ^ 2)).mp
    (show R / (η * a ^ 2) ≤ ‖x‖ by linarith)
  have hsq : a ^ 2 ≤ ‖r‖ ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_pos hη hxp).le
  rw [norm_div, norm_mul, norm_pow]
  apply (div_le_iff₀ (mul_pos hxp (pow_pos hrp 2))).mpr
  nlinarith

set_option maxHeartbeats 800000 in
-- All compact field hypotheses are supplied on the same complete state ball.
lemma compact_uniform_field {a η₀ η R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hη : 0 < η) (hR : 0 ≤ R) (hηcap : η ≤ η₀) (hηquarter : η ≤ 1 / 4)
    (hfactor : ∀ q : ℂ, ‖q‖ ≤ η₀ →
      (1 / 2 : ℝ) ≤ (prefixRootFactor q).re ∧ ‖prefixRootFactor q‖ ≤ 2)
    (i : Fin 7) {s x : ℂ} (hsH : s ∈ note9FullDomain)
    (hrlo : ∀ t ∈ Icc (0 : ℝ) 1, a ≤ ‖positivePieceRoot i s t‖)
    (hrup : ∀ t ∈ Icc (0 : ℝ) 1, ‖positivePieceRoot i s t‖ ≤ 20)
    (hxQ : R / (η * a ^ 2) + 1 ≤ ‖x‖)
    (hxM : 1 ≤ ‖x‖) (hxR : 2 * R ≤ ‖x‖) (hxLip : 2 * compactFieldLip a ≤ ‖x‖) :
    Continuous (compactBallField R i s x) ∧
      (∀ p, ‖compactBallField R i s x p‖ ≤ compactFieldBound a) ∧
      (∀ (t : PrefixTime) (b d : PrefixStateBall R),
        ‖compactBallField R i s x (t, b) - compactBallField R i s x (t, d)‖ ≤
          (1 / 2 : ℝ) * ‖(b : PrefixState) - (d : PrefixState)‖) ∧
      ∀ (t : PrefixTime) (b : PrefixStateBall R),
        a / 2 ≤ ‖prefixAnchoredRoot (positivePieceRoot i s t) x ((b : PrefixState) 1)‖ ∧
        ‖prefixAnchoredRoot (positivePieceRoot i s t) x ((b : PrefixState) 1)‖ ≤ 40 ∧
        ‖(b : PrefixState) 1 / (x * positivePieceRoot i s t ^ 2)‖ ≤ 1 / 4 := by
  have hxp : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxp
  have hcoord (b : PrefixStateBall R) (j : Fin 2) : ‖(b : PrefixState) j‖ ≤ R :=
    (norm_le_pi_norm (b : PrefixState) j).trans (by simpa only [mem_closedBall,
      dist_zero_right] using b.property)
  have hq (t : PrefixTime) (b : PrefixStateBall R) :
      ‖(b : PrefixState) 1 / (x * positivePieceRoot i s t ^ 2)‖ ≤ η :=
    compact_ratio_bound ha hη (hrlo t t.property) hR hxQ (hcoord b 1)
  have hfac (t : PrefixTime) (b : PrefixStateBall R) :=
    hfactor _ ((hq t b).trans hηcap)
  have hvl (t : PrefixTime) (b : PrefixStateBall R) : a / 2 ≤
      ‖prefixAnchoredRoot (positivePieceRoot i s t) x ((b : PrefixState) 1)‖ := by
    have hh := prefixAnchoredRoot_norm_lower (hfac t b).1
    linarith [hrlo t t.property]
  have hvu (t : PrefixTime) (b : PrefixStateBall R) :
      ‖prefixAnchoredRoot (positivePieceRoot i s t) x ((b : PrefixState) 1)‖ ≤ 40 := by
    rw [prefixAnchoredRoot, norm_mul]
    nlinarith [mul_le_mul (hrup t t.property) (hfac t b).2
      (norm_nonneg _) (by norm_num : 0 ≤ (20 : ℝ))]
  have hw (b : PrefixStateBall R) : ‖(1 + (b : PrefixState) 0 / x)⁻¹‖ ≤ 2 :=
    (prefix_normalized_inverse_norm hxp (hcoord b 0) hxR).2
  have hrootCont : Continuous (fun t : PrefixTime => positivePieceRoot i s t) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (positiveRoot_time_differentiable i hsH t.property).continuousAt.comp
      continuous_subtype_val.continuousAt
  have hcont : Continuous (compactBallField R i s x) := by
    have hr : Continuous (fun p : PrefixTime × PrefixStateBall R => positivePieceRoot i s p.1) :=
      hrootCont.comp continuous_fst
    have hb (j : Fin 2) : Continuous (fun p : PrefixTime × PrefixStateBall R =>
        (p.2 : PrefixState) j) := (continuous_apply j).comp
      (continuous_subtype_val.comp continuous_snd)
    have hrn (p : PrefixTime × PrefixStateBall R) : positivePieceRoot i s p.1 ≠ 0 :=
      positivePieceRoot_ne_zero i hsH p.1.property
    have hratio : Continuous (fun p : PrefixTime × PrefixStateBall R =>
        (p.2 : PrefixState) 1 / (x * positivePieceRoot i s p.1 ^ 2)) :=
      (hb 1).div (continuous_const.mul (hr.pow 2))
        (fun p => mul_ne_zero hx0 (pow_ne_zero 2 (hrn p)))
    have hsqrt : Continuous (fun p : PrefixTime × PrefixStateBall R =>
        prefixRootFactor ((p.2 : PrefixState) 1 / (x * positivePieceRoot i s p.1 ^ 2))) := by
      apply continuous_iff_continuousAt.mpr
      intro p
      have hreal : 0 < (1 + (p.2 : PrefixState) 1 /
          (x * positivePieceRoot i s p.1 ^ 2)).re := by
        have hh := (abs_le.mp (Complex.abs_re_le_norm ((p.2 : PrefixState) 1 /
          (x * positivePieceRoot i s p.1 ^ 2)))).1
        simp only [Complex.add_re, Complex.one_re]
        linarith [hq p.1 p.2]
      exact (Complex.continuousAt_sqrt (Or.inl hreal.le)).comp
        (f := fun p : PrefixTime × PrefixStateBall R => 1 + (p.2 : PrefixState) 1 /
          (x * positivePieceRoot i s p.1 ^ 2)) (continuous_const.add hratio).continuousAt
    have hV : Continuous (fun p : PrefixTime × PrefixStateBall R =>
        prefixAnchoredRoot (positivePieceRoot i s p.1) x ((p.2 : PrefixState) 1)) := hr.mul hsqrt
    have hVn (p : PrefixTime × PrefixStateBall R) :
        prefixAnchoredRoot (positivePieceRoot i s p.1) x ((p.2 : PrefixState) 1) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hvl p.1 p.2))
    have hW : Continuous (fun p : PrefixTime × PrefixStateBall R =>
        (1 + (p.2 : PrefixState) 0 / x)⁻¹) :=
      (continuous_const.add ((hb 0).div_const x)).inv₀ (fun p => norm_pos_iff.mp
        (lt_of_lt_of_le (by norm_num) (prefix_normalized_inverse_norm hxp (hcoord p.2 0) hxR).1))
    have hγ : Continuous (fun p : PrefixTime × PrefixStateBall R => positivePieceVelocity i p.1) :=
      (seven_velocity_continuous i).comp (continuous_subtype_val.comp continuous_fst)
    apply continuous_pi
    intro j
    fin_cases j
    · exact hγ.mul (hV.inv₀ hVn)
    · exact hγ.mul (((continuous_const.mul hV).mul hW).add
        ((continuous_const.mul continuous_const).mul (hW.pow 4)))
  refine ⟨hcont, ?_, ?_, fun t b => ⟨hvl t b, hvu t b, (hq t b).trans hηquarter⟩⟩
  · intro p
    change ‖prefixNormalizedField _ _ _ _‖ ≤ _
    rw [prefixNormalizedField_pair]
    exact compact_pair_norm ha ha1 (seven_velocity_norm i p.1) hxM (hvl p.1 p.2)
      (hvu p.1 p.2) (hw p.2)
  · intro t b d
    have hrn : positivePieceRoot i s t ≠ 0 := positivePieceRoot_ne_zero i hsH t.property
    have hBD : ‖(b : PrefixState) 1 - (d : PrefixState) 1‖ ≤
        ‖(b : PrefixState) - (d : PrefixState)‖ :=
      norm_le_pi_norm ((b : PrefixState) - (d : PrefixState)) (1 : Fin 2)
    have hVD : ‖prefixAnchoredRoot (positivePieceRoot i s t) x ((b : PrefixState) 1) -
        prefixAnchoredRoot (positivePieceRoot i s t) x ((d : PrefixState) 1)‖ ≤
        ‖(b : PrefixState) - (d : PrefixState)‖ / (‖x‖ * a) := by
      apply (prefixAnchoredRoot_lipschitz hrn hx0 (hfac t b).1 (hfac t d).1).trans
      apply div_le_div₀ (norm_nonneg _) hBD (by positivity)
      gcongr
      exact hrlo t t.property
    have hAD : ‖(b : PrefixState) 0 - (d : PrefixState) 0‖ ≤
        ‖(b : PrefixState) - (d : PrefixState)‖ :=
      norm_le_pi_norm ((b : PrefixState) - (d : PrefixState)) (0 : Fin 2)
    have hWD := prefix_normalized_inverse_difference hxp (hcoord b 0) (hcoord d 0) hxR hAD
    change ‖prefixNormalizedField _ _ _ _ - prefixNormalizedField _ _ _ _‖ ≤ _
    rw [prefixNormalizedField_pair, prefixNormalizedField_pair]
    apply (compact_pair_difference ha (norm_nonneg _) (seven_velocity_norm i t) hxM
      (hvl t b) (hvl t d) (hvu t d) (hw b) (hw d) hVD hWD).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (div_le_iff₀ hxp).mpr (by linarith)

/-- Uniform data for every original piece on a fixed compact parameter set. -/
theorem exists_compact_field (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ compactReturnDomain) : ∃ a M R T : ℝ,
    0 < a ∧ a ≤ 1 ∧ M = compactFieldBound a ∧ 0 < M ∧ R = 8 * M ∧ 0 < T ∧
    (∀ s ∈ K, ∀ (i : Fin 7) t, t ∈ Icc (0 : ℝ) 1 → a ≤ ‖positivePieceRoot i s t‖) ∧
    ∀ (i : Fin 7) (s x : ℂ), s ∈ K → T ≤ ‖x‖ →
      a ≤ ‖positivePieceRoot i s 0‖ ∧ 2 * R + 2 ≤ ‖x‖ ∧
      Continuous (compactBallField R i s x) ∧
      (∀ p, ‖compactBallField R i s x p‖ ≤ M) ∧
      (∀ (t : PrefixTime) (b d : PrefixStateBall R),
        ‖compactBallField R i s x (t, b) - compactBallField R i s x (t, d)‖ ≤
          (1 / 2 : ℝ) * ‖(b : PrefixState) - (d : PrefixState)‖) ∧
      ∀ (t : PrefixTime) (b : PrefixStateBall R),
        a / 2 ≤ ‖prefixAnchoredRoot (positivePieceRoot i s t) x ((b : PrefixState) 1)‖ ∧
        ‖prefixAnchoredRoot (positivePieceRoot i s t) x ((b : PrefixState) 1)‖ ≤ 40 ∧
        ‖(b : PrefixState) 1 / (x * positivePieceRoot i s t ^ 2)‖ ≤ 1 / 4 := by
  obtain ⟨a, ha, ha1, hgap⟩ := exists_compact_root_gap K hK
    (hsub.trans compactReturnDomain_subset)
  obtain ⟨η₀, hη₀, hfactor⟩ := exists_prefix_factor_disk
  let η := min η₀ (1 / 4 : ℝ)
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  let M := compactFieldBound a
  let R := 8 * M
  have hM : 0 < M := by dsimp [M, compactFieldBound]; positivity
  have hR : 0 ≤ R := by positivity
  let T := max (R / (η * a ^ 2) + 1) (max (2 * R + 2) (2 * compactFieldLip a))
  have hT : 0 < T := by
    have hh : 0 ≤ R / (η * a ^ 2) := by positivity
    exact lt_of_lt_of_le (by linarith : 0 < R / (η * a ^ 2) + 1) (le_max_left _ _)
  refine ⟨a, M, R, T, ha, ha1, rfl, hM, rfl, hT, hgap, ?_⟩
  intro i s x hs hx
  have hQ : R / (η * a ^ 2) + 1 ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hbig : 2 * R + 2 ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hLip : 2 * compactFieldLip a ≤ ‖x‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hfield := compact_uniform_field ha ha1 hη hR (min_le_left _ _) (min_le_right _ _)
    hfactor i (compactReturnDomain_subset (hsub hs)) (fun t ht => hgap s hs i t ht)
    (fun t ht => positiveRoot_norm (hsub hs).2.le i ht) hQ (by linarith) (by linarith) hLip
  exact ⟨hgap s hs i 0 (by norm_num), hbig, hfield⟩

end WP.Analysis.PainleveCompactReturn
