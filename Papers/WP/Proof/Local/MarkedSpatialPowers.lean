import Papers.WP.Proof.Local.MarkedSpatialEdge

/-! Higher powers of the actual Kesten increment. Generalizes the
degree-five layer-cake estimate of BCActualAngularPolynomialMomentTransfer
and the shift in BCActualOrdinaryAngularDegreeLabelMoments. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open WP.V5.Brownian.BC.VertexRoot
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.AngularMoments

theorem lintegral_pow_succ_le_of_exponential_tail (r : ℕ) {α : Type*} [MeasurableSpace α]
    (D : ℝ≥0∞) (hD : D ≠ ∞) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ (μ : Measure α) (f : α → ℝ), Measurable f →
      (∀ t : ℝ, 0 < t → μ {x | t < |f x|} ≤ D * ENNReal.ofReal (Real.exp (-t / 2))) →
      (∫⁻ x, ENNReal.ofReal (|f x| ^ (r+1)) ∂μ) ≤ M := by
  let g (t : ℝ) := ((r : ℝ)+1) * t ^ r
  let q (t : ℝ) := Real.exp (-t / 2) * g t
  have hq : IntegrableOn q (Ioi 0) := by
    have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ))
      (s := (r : ℝ)) (b := (1 / 2 : ℝ))
      (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg r)) (by norm_num) (by norm_num)
    refine Integrable.congr (hbase.const_mul ((r : ℝ)+1)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [q,g]
    rw [show t ^ (r : ℝ) = t ^ r from Real.rpow_natCast t r, Real.rpow_one]
    have he : -(1 / 2 : ℝ) * t = -t / 2 := by ring
    rw [he]
    ring
  have hqpos : 0 ≤ᵐ[volume.restrict (Ioi 0)] q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    dsimp only [q,g]
    positivity
  have hqFin : (∫⁻ t in Ioi 0, ENNReal.ofReal (q t)) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hq.aestronglyMeasurable hqpos).mpr hq
  refine ⟨D * (∫⁻ t in Ioi 0, ENNReal.ofReal (q t)),ENNReal.mul_ne_top hD hqFin,?_⟩
  intro μ f hf htail
  have hg : Continuous g := continuous_const.mul (continuous_id.pow r)
  have hMeas : Measurable q :=
    ((Real.continuous_exp.comp (continuous_id.neg.div_const 2)).mul hg).measurable
  have hfAbs : Measurable (fun x => |f x|) := continuous_abs.measurable.comp hf
  have hnn : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ g t :=
    by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0 < t at ht
      exact mul_nonneg (by positivity) (pow_nonneg ht.le _)
  have hpow (v : ℝ) : (∫ t in 0..v, g t) = v ^ (r+1) := by
    unfold g
    rw [intervalIntegral.integral_const_mul, integral_pow,zero_pow (by omega : r+1 ≠ 0),sub_zero]
    field_simp
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (ae_of_all μ fun x => abs_nonneg (f x)) hfAbs.aemeasurable
    (fun v _ => hg.intervalIntegrable _ _) hnn
  simp only [hpow] at hlayer
  rw [hlayer, ← lintegral_const_mul _ hMeas.ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htn : 0 ≤ g t := by
    change 0 < t at ht
    exact mul_nonneg (by positivity) (pow_nonneg ht.le _)
  change μ {a | t < |f a|} * ENNReal.ofReal (g t) ≤ D * ENNReal.ofReal (q t)
  rw [show q t = Real.exp (-t / 2) * g t from rfl,
    ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc]
  exact mul_le_mul' (htail t ht) le_rfl

private theorem exp_degree_shift (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) (n : ℕ) :
    (2 / b) ^ n * Real.exp (-((2 * (2 / b) + t) * ((n + 3 : ℕ) : ℝ)) / 2) ≤
      Real.exp (-t / 2) := by
  let r : ℝ := 2 / b
  have hr : 0 ≤ r := by positivity
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hExp : -((2 * r + t) * ((n + 3 : ℕ) : ℝ)) / 2 ≤ (n : ℝ) * (-r) + (-t / 2) := by
    push_cast
    nlinarith [mul_nonneg ht hn, mul_nonneg hr hn]
  have hRatio : r * Real.exp (-r) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos r)]
    linarith [Real.add_one_le_exp r]
  calc
    _ ≤ r ^ n * Real.exp ((n : ℝ) * (-r) + (-t / 2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (pow_nonneg hr _)
    _ = (r * Real.exp (-r)) ^ n * Real.exp (-t / 2) := by
      rw [Real.exp_add, Real.exp_nat_mul, mul_pow, mul_assoc]
    _ ≤ _ := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ r * Real.exp (-r)) hRatio n
      simpa only [one_pow,one_mul] using mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)

private def ordinaryAngularLabelOvershoot (K : ℕ) (m x : ℝ) : ℝ :=
  max 0 (|x| / (K : ℝ) ^ 2 - m)

private theorem measurable_ordinaryAngularLabelOvershoot (K : ℕ) (m : ℝ) :
    Measurable (ordinaryAngularLabelOvershoot K m) :=
  measurable_const.max ((continuous_abs.measurable.div_const _).sub measurable_const)

private theorem ordinaryAngularConditionalLabel_overshoot_tail :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∃ m : ℝ, 0 ≤ m ∧ ∀ (n i : ℕ) (t : ℝ), 0 < t →
      ordinaryAngularConditionalLabel (n + 3) i
        {x | t < |ordinaryAngularLabelOvershoot (n + 3) m x|} ≤
        D * ENNReal.ofReal (Real.exp (-t / 2)) := by
  obtain ⟨A,B,C,hA,hAF,hB,hBF,hCF,h⟩ := ordinaryAngularConditionalLabel_tail
  let r : ℝ := 2 / B.toReal
  let m := 2 * r
  let D : ℝ≥0∞ := A⁻¹ * 16 * C * ENNReal.ofReal (Real.pi / 2)
  have hD : D ≠ ∞ := by
    dsimp only [D]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hA.ne') (by simp)) hCF)
      ENNReal.ofReal_ne_top
  have hBR : 0 < B.toReal := ENNReal.toReal_pos hB.ne' hBF
  have hm : 0 ≤ m := by positivity
  refine ⟨D,hD,m,hm,?_⟩
  intro n i t ht
  let K := n + 3
  let u := (m + t) * (K : ℝ)
  have hu : 0 ≤ u := by positivity
  have hK : 0 < (K : ℝ) := by dsimp [K]; positivity
  have hSet : {x | t < |ordinaryAngularLabelOvershoot K m x|} =
      {x | (K : ℝ) * u < |x|} := by
    ext x
    have hn : 0 ≤ ordinaryAngularLabelOvershoot K m x := le_max_left _ _
    rw [mem_ofPred_eq, mem_ofPred_eq, abs_of_nonneg hn]
    unfold ordinaryAngularLabelOvershoot
    rw [lt_max_iff, or_iff_right (not_lt_of_ge ht.le), lt_sub_iff_add_lt,
      lt_div_iff₀ (pow_pos hK _)]
    dsimp only [u]
    ring_nf
  rw [hSet]
  apply (h n i u hu).trans
  have hLFin : (A * B ^ n)⁻¹ * ((2 : ℝ≥0∞) ^ (n + 4) *
      (C * ENNReal.ofReal ((Real.pi / 2) * Real.exp (-u / 2)))) ≠ ∞ := by
    exact ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (mul_ne_zero hA.ne' (pow_ne_zero _ hB.ne')))
      (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hCF ENNReal.ofReal_ne_top))
  apply (ENNReal.toReal_le_toReal hLFin (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top)).mp
  have hR : Real.pi / 2 ≥ 0 := by positivity
  have hC0 : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  simp only [D, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal hR,
    ENNReal.toReal_ofReal (mul_nonneg hR (Real.exp_nonneg _))]
  rw [show (A.toReal * B.toReal ^ n)⁻¹ * (2 ^ (n + 4) *
        (C.toReal * (Real.pi / 2 * Real.exp (-u / 2)))) =
      A.toReal⁻¹ * 16 * C.toReal * (Real.pi / 2) *
        ((2 / B.toReal) ^ n * Real.exp (-u / 2)) by
    rw [mul_inv_rev,pow_add,← inv_pow,div_pow]
    ring]
  exact mul_le_mul_of_nonneg_left (exp_degree_shift B.toReal t hBR ht.le n) (by positivity)

private theorem ordinaryAngularConditionalLabel_univ_le (K i : ℕ) :
    ordinaryAngularConditionalLabel K i univ ≤ 1 := by
  unfold ordinaryAngularConditionalLabel
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_ordinaryAngularOutgoingLabel i) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]
  generalize h : rootPatchMeasure (ordinaryAngularDegreeSet K) = x
  by_cases h0 : x = 0
  · simp [h0]
  by_cases hF : x = ∞
  · simp [hF]
  · rw [ENNReal.inv_mul_cancel h0 hF]

private theorem power_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℕ) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  rcases le_total a b with h | h
  · apply (pow_le_pow_left₀ (add_nonneg ha hb) (show a+b ≤ 2*b by linarith) q).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha q)) (by positivity)
  · apply (pow_le_pow_left₀ (add_nonneg ha hb) (show a+b ≤ 2*a by linarith) q).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hb q)) (by positivity)

theorem ordinaryAngularConditionalLabel_moment_le (r : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n i : ℕ,
      (∫⁻ x, ENNReal.ofReal (|x| ^ (r+1)) ∂ordinaryAngularConditionalLabel (n + 3) i) ≤
        C * (((n + 3 : ℕ) : ℝ≥0∞) ^ (2*(r+1))) := by
  obtain ⟨D,hDF,m,hm,hTail⟩ := ordinaryAngularConditionalLabel_overshoot_tail
  obtain ⟨M,hMF,hMoment⟩ := lintegral_pow_succ_le_of_exponential_tail r (α := ℝ) D hDF
  let C := ((2 : ℝ≥0∞) ^ (r+1)) * (ENNReal.ofReal (m ^ (r+1)) + M)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top,hMF⟩)
  refine ⟨C,hC,?_⟩
  intro n i
  let K := n + 3
  let μ := ordinaryAngularConditionalLabel K i
  let f := ordinaryAngularLabelOvershoot K m
  have hf : Measurable f := measurable_ordinaryAngularLabelOvershoot K m
  have hOur := hMoment μ f hf (hTail n i)
  have hK : 0 < (K : ℝ) := by dsimp [K]; positivity
  have hK10 : ENNReal.ofReal ((K : ℝ) ^ (2*(r+1))) = ((K : ℕ) : ℝ≥0∞) ^ (2*(r+1)) := by
    rw [ENNReal.ofReal_pow hK.le]
    simp
  have hbound (x : ℝ) : ENNReal.ofReal (|x| ^ (r+1)) ≤ ((K : ℕ) : ℝ≥0∞) ^ (2*(r+1)) *
      (2 ^ (r+1) * (ENNReal.ofReal (m ^ (r+1)) + ENNReal.ofReal (|f x| ^ (r+1)))) := by
    have hf0 : 0 ≤ f x := le_max_left _ _
    have hLe : |x| ≤ (K : ℝ) ^ 2 * (m + f x) := by
      have hh : |x| / (K : ℝ) ^ 2 - m ≤ f x := le_max_right _ _
      rw [mul_comm]
      exact (div_le_iff₀ (pow_pos hK _)).mp (by linarith)
    have hEx := pow_le_pow_left₀ (abs_nonneg x) hLe (r+1)
    rw [mul_pow, ← pow_mul] at hEx
    change |x| ^ (r+1) ≤ (K : ℝ) ^ (2*(r+1)) * (m + f x) ^ (r+1) at hEx
    have hv := ENNReal.ofReal_le_ofReal hEx
    rw [ENNReal.ofReal_mul (by positivity),hK10] at hv
    have hSplit := ENNReal.ofReal_le_ofReal (power_add_le m (f x) hm hf0 (r+1))
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 : ℝ) ^ (r+1))),
      ENNReal.ofReal_add (pow_nonneg hm _) (pow_nonneg hf0 _),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at hSplit
    rw [abs_of_nonneg hf0]
    exact hv.trans (mul_le_mul' le_rfl hSplit)
  have hFmeas : Measurable (fun x => ENNReal.ofReal (|f x| ^ (r+1))) :=
    ((continuous_abs.measurable.comp hf).pow_const (r+1)).ennreal_ofReal
  calc
    _ ≤ ∫⁻ x, ((K : ℕ) : ℝ≥0∞) ^ (2*(r+1)) *
      (2 ^ (r+1) * (ENNReal.ofReal (m ^ (r+1)) + ENNReal.ofReal (|f x| ^ (r+1)))) ∂μ :=
      lintegral_mono hbound
    _ = (((K : ℕ) : ℝ≥0∞) ^ (2*(r+1))) *
      (2 ^ (r+1) * (ENNReal.ofReal (m ^ (r+1)) * μ univ +
        ∫⁻ x, ENNReal.ofReal (|f x| ^ (r+1)) ∂μ)) := by
      let F (x : ℝ) := ENNReal.ofReal (m ^ (r+1)) + ENNReal.ofReal (|f x| ^ (r+1))
      have hF : Measurable F := measurable_const.add hFmeas
      have hG : Measurable (fun x => ((2 : ℝ≥0∞) ^ (r+1)) * F x) := measurable_const.mul hF
      change (∫⁻ x, ((K : ℕ) : ℝ≥0∞) ^ (2*(r+1)) * (((2 : ℝ≥0∞) ^ (r+1)) * F x) ∂μ) = _
      rw [lintegral_const_mul _ hG,lintegral_const_mul _ hF]
      dsimp only [F]
      rw [lintegral_add_left (f := fun _ : ℝ => ENNReal.ofReal (m ^ (r+1))) measurable_const
        (fun x => ENNReal.ofReal (|f x| ^ (r+1))),lintegral_const]
    _ ≤ _ := by
      rw [mul_comm C]
      unfold C
      apply mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add _ hOur))
      exact (mul_le_mul' le_rfl (ordinaryAngularConditionalLabel_univ_le _ _)).trans_eq (mul_one _)

private theorem oneChild_actualAngularLabel_moment_finite (r : ℕ) :
    (∫⁻ x, ENNReal.ofReal (|x| ^ (r+1)) ∂ordinaryAngularConditionalLabel 2 1) ≠ ∞ := by
  let μ := ordinaryAngularConditionalLabel 2 1
  let f (x : ℝ) := x / 2
  have hf : Measurable f := measurable_id.div_const _
  obtain ⟨D,hD,hTail⟩ := ordinaryAngularConditionalLabel_fixedDegree_tail 2 1
  obtain ⟨M,hM,hMoment⟩ := lintegral_pow_succ_le_of_exponential_tail r (α := ℝ) D hD
  have hTail' (t : ℝ) (ht : 0 < t) :
      μ {x | t < |f x|} ≤ D * ENNReal.ofReal (Real.exp (-t / 2)) := by
    have he : {x : ℝ | t < |f x|} = {x : ℝ | (2 : ℝ) * t < |x|} := by
      ext x
      change t < |x / 2| ↔ (2 : ℝ) * t < |x|
      rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ)), lt_div_iff₀
        (by norm_num : 0 < (2 : ℝ)), mul_comm t]
    rw [he]
    exact hTail t ht.le
  have hReal (x : ℝ) : |x| ^ (r+1) = 2 ^ (r+1) * |f x| ^ (r+1) := by
    change |x| ^ (r+1) = 2 ^ (r+1) * |x / 2| ^ (r+1)
    rw [abs_div,abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    rw [div_pow,mul_div_cancel₀ _ (by positivity)]
  have hEq (x : ℝ) : ENNReal.ofReal (|x| ^ (r+1)) = 2 ^ (r+1) * ENNReal.ofReal (|f x| ^ (r+1)) := by
    rw [hReal, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ (r+1)),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have hfm : Measurable (fun x => ENNReal.ofReal (|f x| ^ (r+1))) :=
    ((continuous_abs.measurable.comp hf).pow_const (r+1)).ennreal_ofReal
  change (∫⁻ x, ENNReal.ofReal (|x| ^ (r+1)) ∂μ) ≠ ∞
  rw [show (∫⁻ x, ENNReal.ofReal (|x| ^ (r+1)) ∂μ) =
    ∫⁻ x, 2 ^ (r+1) * ENNReal.ofReal (|f x| ^ (r+1)) ∂μ from lintegral_congr hEq]
  rw [lintegral_const_mul _ hfm]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hM)
    (mul_le_mul' le_rfl (hMoment μ f hf hTail'))

/-- All actual outgoing angular marginals have a moment of order r+1 bounded by a
single polynomial in the ordinary black degree. -/
theorem ordinaryAngularConditionalLabel_moment_polynomial (r : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ K i : ℕ, 0 < i → i < K →
      (∫⁻ x, ENNReal.ofReal (|x| ^ (r+1)) ∂ordinaryAngularConditionalLabel K i) ≤
        C * ((K : ℝ≥0∞) ^ (2*(r+1))) := by
  obtain ⟨C,hC,h⟩ := ordinaryAngularConditionalLabel_moment_le r
  let B := ∫⁻ x, ENNReal.ofReal (|x| ^ (r+1)) ∂ordinaryAngularConditionalLabel 2 1
  have hB : B ≠ ∞ := oneChild_actualAngularLabel_moment_finite r
  refine ⟨C + B,ENNReal.add_ne_top.mpr ⟨hC,hB⟩,?_⟩
  intro K i hi hKi
  by_cases hK : K = 2
  · have hi1 : i = 1 := by omega
    subst K
    subst i
    change B ≤ (C + B) * (2 : ℝ≥0∞) ^ (2*(r+1))
    have h1 : 1 ≤ (2 : ℝ≥0∞) ^ (2*(r+1)) := one_le_pow₀ (by norm_num)
    calc
      B = B * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul' le_add_self h1
  · have hKN : K - 3 + 3 = K := by omega
    have h' := h (K - 3) i
    rw [hKN] at h'
    exact h'.trans (mul_le_mul' le_self_add le_rfl)

open CyclicReroot CutRootComparison CodeCoordinates WP.V5.Brownian.BC.Geometry

theorem kesten_abs_pow_succ (r : ℕ) :
    (∫⁻ d, ENNReal.ofReal (|actualBlackMutantPhysicalLabelIncrement d| ^ (r+1))
        ∂blackMutantRootMeasure) ≠ ∞ := by
  obtain ⟨C,hC,hMom⟩ := ordinaryAngularConditionalLabel_moment_polynomial r
  let q := 2 * (r+1)
  have hPoly : (∑' k : ℕ, (((k+1 : ℕ) : ℝ≥0∞) ^ (q+1)) * rawOffspringWeight k) ≠ ∞ := by
    have h := cutRoot_rpow_moment_ne_top ((q+1 : ℕ) : ℝ)
    rw [cutRoot_degree_lintegral (fun K => ENNReal.ofReal ((K : ℝ) ^ ((q+1 : ℕ) : ℝ)))] at h
    simpa only [Real.rpow_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast] using h
  let f (x : ℝ) := ENNReal.ofReal (|x| ^ (r+1))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (measurable_id.abs.pow_const (r+1))
  rw [actualBlackKestenLabel_lintegral_eq_spatialRank_sum hf]
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hPoly)
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  let K : ℝ≥0∞ := ((k+1 : ℕ) : ℝ≥0∞)
  have hMean (j : Fin k) :
      (∫⁻ x, f (x j) ∂actualAlternatingDisplacementLaw false k) ≤ C * K ^ q := by
    rw [← lintegral_map hf (measurable_pi_apply j),
      actualAlternatingDisplacementLaw_typeZero_marginal]
    exact hMom (k+1) (j.val + 1) (by omega) (by omega)
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hMean j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  rw [actualAlternatingOffspringLaw_typeZero_atom]
  calc
    _ ≤ rawOffspringWeight k * (K * (C * K ^ q)) :=
      mul_le_mul' le_rfl (hSum.trans (mul_le_mul' (Nat.cast_le.mpr (Nat.le_succ k)) le_rfl))
    _ = _ := by rw [pow_succ]; dsimp only [K]; ac_rfl

end WP.V5.Brownian.BC.OrdinaryOffspring.AngularMoments
