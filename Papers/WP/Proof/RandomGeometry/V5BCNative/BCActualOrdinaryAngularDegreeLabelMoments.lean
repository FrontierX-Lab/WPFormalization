import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryAngularDegreeLabelTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualAngularPolynomialMomentTransfer

/-! A degree-polynomial fifth displacement moment on the genuine ordinary
angular root law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open WP.V5.Brownian.BC.VertexRoot
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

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

private theorem fifthPower_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 5 ≤ 32 * (a ^ 5 + b ^ 5) := by
  rcases le_total a b with hab | hba
  · calc
      _ ≤ (2 * b) ^ 5 := pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) _
      _ = 32 * b ^ 5 := by ring
      _ ≤ _ := by nlinarith [pow_nonneg ha 5]
  · calc
      _ ≤ (2 * a) ^ 5 := pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) _
      _ = 32 * a ^ 5 := by ring
      _ ≤ _ := by nlinarith [pow_nonneg hb 5]

/-- The fifth moments of the true signed ordinary angular increments grow at
most polynomially in the actual black degree. -/
theorem ordinaryAngularConditionalLabel_fifthMoment_le :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n i : ℕ,
      (∫⁻ x, ENNReal.ofReal (|x| ^ 5) ∂ordinaryAngularConditionalLabel (n + 3) i) ≤
        C * (((n + 3 : ℕ) : ℝ≥0∞) ^ 10) := by
  obtain ⟨D,hDF,m,hm,hTail⟩ := ordinaryAngularConditionalLabel_overshoot_tail
  obtain ⟨M,hMF,hMoment⟩ := lintegral_absPowFive_le_of_exponential_tail (α := ℝ) D hDF
  let C := (32 : ℝ≥0∞) * (ENNReal.ofReal (m ^ 5) + M)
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
  have hK10 : ENNReal.ofReal ((K : ℝ) ^ 10) = ((K : ℕ) : ℝ≥0∞) ^ 10 := by
    rw [ENNReal.ofReal_pow hK.le]
    simp
  have hbound (x : ℝ) : ENNReal.ofReal (|x| ^ 5) ≤ ((K : ℕ) : ℝ≥0∞) ^ 10 *
      (32 * (ENNReal.ofReal (m ^ 5) + ENNReal.ofReal (|f x| ^ 5))) := by
    have hf0 : 0 ≤ f x := le_max_left _ _
    have hLe : |x| ≤ (K : ℝ) ^ 2 * (m + f x) := by
      have hh : |x| / (K : ℝ) ^ 2 - m ≤ f x := le_max_right _ _
      rw [mul_comm]
      exact (div_le_iff₀ (pow_pos hK _)).mp (by linarith)
    have hEx := pow_le_pow_left₀ (abs_nonneg x) hLe 5
    rw [mul_pow, ← pow_mul] at hEx
    change |x| ^ 5 ≤ (K : ℝ) ^ 10 * (m + f x) ^ 5 at hEx
    have hv := ENNReal.ofReal_le_ofReal hEx
    rw [ENNReal.ofReal_mul (by positivity),hK10] at hv
    have hSplit := ENNReal.ofReal_le_ofReal (fifthPower_add_le m (f x) hm hf0)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (32 : ℝ)),
      ENNReal.ofReal_add (pow_nonneg hm _) (pow_nonneg hf0 _),ENNReal.ofReal_ofNat] at hSplit
    rw [abs_of_nonneg hf0]
    exact hv.trans (mul_le_mul' le_rfl hSplit)
  have hFmeas : Measurable (fun x => ENNReal.ofReal (|f x| ^ 5)) :=
    ((continuous_abs.measurable.comp hf).pow_const 5).ennreal_ofReal
  calc
    _ ≤ ∫⁻ x, ((K : ℕ) : ℝ≥0∞) ^ 10 *
      (32 * (ENNReal.ofReal (m ^ 5) + ENNReal.ofReal (|f x| ^ 5))) ∂μ :=
      lintegral_mono hbound
    _ = (((K : ℕ) : ℝ≥0∞) ^ 10) *
      (32 * (ENNReal.ofReal (m ^ 5) * μ univ + ∫⁻ x, ENNReal.ofReal (|f x| ^ 5) ∂μ)) := by
      let F (x : ℝ) := ENNReal.ofReal (m ^ 5) + ENNReal.ofReal (|f x| ^ 5)
      have hF : Measurable F := measurable_const.add hFmeas
      have hG : Measurable (fun x => (32 : ℝ≥0∞) * F x) := measurable_const.mul hF
      change (∫⁻ x, ((K : ℕ) : ℝ≥0∞) ^ 10 * ((32 : ℝ≥0∞) * F x) ∂μ) = _
      rw [lintegral_const_mul _ hG,lintegral_const_mul _ hF]
      dsimp only [F]
      rw [lintegral_add_left (f := fun _ : ℝ => ENNReal.ofReal (m ^ 5)) measurable_const
        (fun x => ENNReal.ofReal (|f x| ^ 5)),lintegral_const]
    _ ≤ _ := by
      rw [mul_comm C]
      unfold C
      apply mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add _ hOur))
      exact (mul_le_mul' le_rfl (ordinaryAngularConditionalLabel_univ_le _ _)).trans_eq (mul_one _)

private theorem oneChild_actualAngularLabel_fifthMoment_finite :
    (∫⁻ x, ENNReal.ofReal (|x| ^ 5) ∂ordinaryAngularConditionalLabel 2 1) ≠ ∞ := by
  let μ := ordinaryAngularConditionalLabel 2 1
  let f (x : ℝ) := x / 2
  have hf : Measurable f := measurable_id.div_const _
  obtain ⟨D,hD,hTail⟩ := ordinaryAngularConditionalLabel_fixedDegree_tail 2 1
  obtain ⟨M,hM,hMoment⟩ := lintegral_absPowFive_le_of_exponential_tail (α := ℝ) D hD
  have hTail' (t : ℝ) (ht : 0 < t) :
      μ {x | t < |f x|} ≤ D * ENNReal.ofReal (Real.exp (-t / 2)) := by
    have he : {x : ℝ | t < |f x|} = {x : ℝ | (2 : ℝ) * t < |x|} := by
      ext x
      change t < |x / 2| ↔ (2 : ℝ) * t < |x|
      rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ)), lt_div_iff₀
        (by norm_num : 0 < (2 : ℝ)), mul_comm t]
    rw [he]
    exact hTail t ht.le
  have hReal (x : ℝ) : |x| ^ 5 = 32 * |f x| ^ 5 := by
    change |x| ^ 5 = 32 * |x / 2| ^ 5
    rw [abs_div,abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    ring
  have hEq (x : ℝ) : ENNReal.ofReal (|x| ^ 5) = 32 * ENNReal.ofReal (|f x| ^ 5) := by
    rw [hReal, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32),ENNReal.ofReal_ofNat]
  have hfm : Measurable (fun x => ENNReal.ofReal (|f x| ^ 5)) :=
    ((continuous_abs.measurable.comp hf).pow_const 5).ennreal_ofReal
  change (∫⁻ x, ENNReal.ofReal (|x| ^ 5) ∂μ) ≠ ∞
  rw [show (∫⁻ x, ENNReal.ofReal (|x| ^ 5) ∂μ) =
    ∫⁻ x, 32 * ENNReal.ofReal (|f x| ^ 5) ∂μ from lintegral_congr hEq]
  rw [lintegral_const_mul _ hfm]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hM)
    (mul_le_mul' le_rfl (hMoment μ f hf hTail'))

/-- All actual outgoing angular marginals have a fifth moment bounded by a
single polynomial in the ordinary black degree. -/
theorem ordinaryAngularConditionalLabel_fifthMoment_polynomial :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ K i : ℕ, 0 < i → i < K →
      (∫⁻ x, ENNReal.ofReal (|x| ^ 5) ∂ordinaryAngularConditionalLabel K i) ≤
        C * ((K : ℝ≥0∞) ^ 10) := by
  obtain ⟨C,hC,h⟩ := ordinaryAngularConditionalLabel_fifthMoment_le
  let B := ∫⁻ x, ENNReal.ofReal (|x| ^ 5) ∂ordinaryAngularConditionalLabel 2 1
  have hB : B ≠ ∞ := oneChild_actualAngularLabel_fifthMoment_finite
  refine ⟨C + B,ENNReal.add_ne_top.mpr ⟨hC,hB⟩,?_⟩
  intro K i hi hKi
  by_cases hK : K = 2
  · have hi1 : i = 1 := by omega
    subst K
    subst i
    change B ≤ (C + B) * (2 : ℝ≥0∞) ^ 10
    have h1 : 1 ≤ (2 : ℝ≥0∞) ^ 10 := by norm_num
    calc
      B = B * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul' le_add_self h1
  · have hKN : K - 3 + 3 = K := by omega
    have h' := h (K - 3) i
    rw [hKN] at h'
    exact h'.trans (mul_le_mul' le_self_add le_rfl)

end WP.V5.Brownian.BC.OrdinaryOffspring
