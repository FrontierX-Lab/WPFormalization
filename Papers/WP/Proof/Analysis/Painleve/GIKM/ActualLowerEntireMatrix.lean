import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSignedVerticalVolterra

/-! Genuine lower FTC and the actual normalized entire lower A-frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveLowerActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayActual
open PainleveRayColumnActual PainleveVerticalActual PainleveCommonColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma lowerShift_add {k : ℤ} {x : ℂ} (w : LowerDomain k x) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    lowerShift k x (lowerShift k x w t) s = lowerShift k x w (t + s) := by
  apply Subtype.ext
  rw [lowerShift_eq _ hs, lowerShift_eq _ ht, lowerShift_eq _ (add_nonneg ht hs)]
  push_cast
  ring

lemma lowerGreenTerm_shift {k : ℤ} {x : ℂ} (z : LowerSpace k x)
    (w : LowerDomain k x) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    verticalConjugate (-t) (lowerGreenTerm k x z (lowerShift k x w t) s) =
      lowerGreenTerm k x z w (t + s) := by
  simp only [lowerGreenTerm, lowerShift_add w ht hs, verticalConjugate_add, neg_add]

lemma lowerGreenIntegral_shift {k : ℤ} {x : ℂ} (z : LowerSpace k x)
    (w : LowerDomain k x) {t : ℝ} (ht : 0 ≤ t) :
    verticalConjugate (-t) (lowerGreenIntegral k x z (lowerShift k x w t)) =
      ∫ s : ℝ in Ioi t, lowerGreenTerm k x z w s := by
  have hL := (verticalConjugateCLM (-t)).integral_comp_comm
    (lowerGreenTerm_integrable z (lowerShift k x w t))
  change (∫ s : ℝ in Ioi 0,
    verticalConjugate (-t) (lowerGreenTerm k x z (lowerShift k x w t) s)) =
      verticalConjugate (-t) (lowerGreenIntegral k x z (lowerShift k x w t)) at hL
  rw [← hL, ← integral_Ioi_translate (lowerGreenTerm k x z w) t]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  exact lowerGreenTerm_shift z w ht hs.le

/-- Exact tail identity on the real lower translation semigroup, before differentiating. -/
lemma actualLowerMatrix_translated_tail (k : ℤ) (x : ℂ) (w : LowerDomain k x)
    {t : ℝ} (ht : 0 ≤ t) :
    verticalConjugate (-t) (actualLowerMatrix k x (lowerShift k x w t)) =
      1 + I • (∫ s : ℝ in Ioi t,
        lowerGreenTerm k x (actualLowerMatrix k x) w s) := by
  have hfixed := actualLowerMatrix_equation k x (lowerShift k x w t)
  change actualLowerMatrix k x (lowerShift k x w t) =
    1 + I • lowerGreenIntegral k x (actualLowerMatrix k x)
      (lowerShift k x w t) at hfixed
  rw [hfixed]
  change verticalConjugateCLM (-t) (1 + I • lowerGreenIntegral k x
    (actualLowerMatrix k x) (lowerShift k x w t)) = _
  rw [map_add, map_smul]
  change verticalConjugate (-t) 1 + I • verticalConjugate (-t)
    (lowerGreenIntegral k x (actualLowerMatrix k x) (lowerShift k x w t)) = _
  rw [verticalConjugate_one, lowerGreenIntegral_shift _ _ ht]

lemma actualLowerMatrix_translated_integral (k : ℤ) (x : ℂ) (w : LowerDomain k x)
    {t : ℝ} (ht : 0 ≤ t) :
    verticalConjugate (-t) (lowerAmbient k x (actualLowerMatrix k x)
      ((w : ℂ) - (t : ℂ) * I)) = actualLowerMatrix k x w - I •
        (∫ s : ℝ in 0..t, lowerGreenTerm k x (actualLowerMatrix k x) w s) := by
  rw [← lowerShift_eq w ht, lowerAmbient_apply,
    actualLowerMatrix_translated_tail k x w ht]
  have hfixed := actualLowerMatrix_equation k x w
  change actualLowerMatrix k x w =
    1 + I • (∫ s : ℝ in Ioi 0,
      lowerGreenTerm k x (actualLowerMatrix k x) w s) at hfixed
  rw [hfixed, ← intervalIntegral.integral_Ioi_sub_Ioi
    (lowerGreenTerm_integrable (actualLowerMatrix k x) w) ht]
  module

lemma lowerLeft_hasDerivAt_zero :
    HasDerivAt (fun t : ℝ => verticalLeft (-t)) (I • sigma3) 0 := by
  have hh := verticalLeft_hasDerivAt_zero.scomp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) (by simp)
  simpa only [neg_zero, Function.comp_def, neg_one_smul, neg_smul, one_smul, neg_neg] using hh

lemma lowerRight_hasDerivAt_zero :
    HasDerivAt (fun t : ℝ => verticalRight (-t)) ((-I) • sigma3) 0 := by
  have hh := verticalRight_hasDerivAt_zero.scomp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) (by simp)
  simpa only [neg_zero, Function.comp_def, neg_one_smul, neg_smul, one_smul] using hh

lemma actualLowerMatrix_conjugate_hasDerivAt (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    HasDerivAt (fun t : ℝ => verticalConjugate (-t)
      (lowerAmbient k x (actualLowerMatrix k x) ((w : ℂ) - (t : ℂ) * I)))
      ((-I) • (deriv (lowerAmbient k x (actualLowerMatrix k x)) (w : ℂ) -
        sigma3 * actualLowerMatrix k x w + actualLowerMatrix k x w * sigma3)) 0 := by
  have hW := (actualLowerMatrix_holomorphic k x).differentiableAt
    ((lowerHolomorphicDomain_isOpen k x).mem_nhds w.property)
  have hline : HasDerivAt (fun t : ℝ => (w : ℂ) - (t : ℂ) * I) (-I) 0 := by
    convert! (Complex.ofRealCLM.hasDerivAt.mul_const I).const_sub (w : ℂ) using 1; simp
  have hcomp := hW.hasDerivAt.scomp_of_eq 0 hline (by simp)
  have hprod := mat2_hasDerivAt_mul_real
    (mat2_hasDerivAt_mul_real lowerLeft_hasDerivAt_zero hcomp)
    lowerRight_hasDerivAt_zero
  convert! hprod using 1
  simp only [neg_zero, verticalLeft_zero, verticalRight_zero, Function.comp_def,
    Complex.ofReal_zero, zero_mul, sub_zero, lowerAmbient_apply,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  module

/-- The actual endpoint FTC is obtained from the translated integral identity on t >= 0. -/
lemma actualLowerMatrix_lower_FTC (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    HasDerivWithinAt (fun t : ℝ => verticalConjugate (-t)
      (lowerAmbient k x (actualLowerMatrix k x) ((w : ℂ) - (t : ℂ) * I)))
      ((-I) • (pulledPhaseResidual k x w * actualLowerMatrix k x w)) (Ici 0) 0 := by
  have hc : Continuous (lowerGreenTerm k x (actualLowerMatrix k x) w) := by
    have hp : Continuous (fun s : ℝ => (w, s)) := continuous_const.prodMk continuous_id
    convert! (lowerGreenTerm_continuous k x (actualLowerMatrix k x)).comp hp using 1
  have hd : HasDerivAt (fun t : ℝ =>
      ∫ s : ℝ in 0..t, lowerGreenTerm k x (actualLowerMatrix k x) w s)
      (lowerGreenTerm k x (actualLowerMatrix k x) w 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hsum : HasDerivAt (fun t : ℝ => actualLowerMatrix k x w + (-I) •
      (∫ s : ℝ in 0..t, lowerGreenTerm k x (actualLowerMatrix k x) w s))
      ((-I) • lowerGreenTerm k x (actualLowerMatrix k x) w 0) 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (actualLowerMatrix k x w)).add
      (hd.fun_const_smul (-I)) using 1
    simp only [zero_add]
  have hsource : lowerGreenTerm k x (actualLowerMatrix k x) w 0 =
      pulledPhaseResidual k x w * actualLowerMatrix k x w := by
    simp [lowerGreenTerm, verticalConjugate, lowerShift, verticalLeft_zero,
      verticalRight_zero]
  rw [hsource] at hsum
  apply hsum.hasDerivWithinAt.congr
  · intro t ht
    simpa only [neg_smul, sub_eq_add_neg] using actualLowerMatrix_translated_integral k x w ht
  · simpa only [neg_smul, sub_eq_add_neg] using
      actualLowerMatrix_translated_integral k x w (le_refl 0)

/-- FULL matrix phase equation, including BOTH terms of the commutator. -/
theorem actualLowerMatrix_hasDerivAt (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    HasDerivAt (lowerAmbient k x (actualLowerMatrix k x))
      (sigma3 * actualLowerMatrix k x w - actualLowerMatrix k x w * sigma3 +
        pulledPhaseResidual k x w * actualLowerMatrix k x w) (w : ℂ) := by
  have hW := (actualLowerMatrix_holomorphic k x).differentiableAt
    ((lowerHolomorphicDomain_isOpen k x).mem_nhds w.property)
  have heq := (uniqueDiffWithinAt_Ici 0).eq_deriv (Ici 0)
    (actualLowerMatrix_conjugate_hasDerivAt k x w).hasDerivWithinAt
    (actualLowerMatrix_lower_FTC k x w)
  have hcancel := congrArg (fun M : Mat2 => ((-I)⁻¹ : ℂ) • M) heq
  simp only [inv_smul_smul₀ (neg_ne_zero.mpr Complex.I_ne_zero)] at hcancel
  apply hW.hasDerivAt.congr_deriv
  calc
    _ = (deriv (lowerAmbient k x (actualLowerMatrix k x)) (w : ℂ) -
        sigma3 * actualLowerMatrix k x w + actualLowerMatrix k x w * sigma3) +
        sigma3 * actualLowerMatrix k x w - actualLowerMatrix k x w * sigma3 := by abel
    _ = _ := by rw [hcancel]; abel

lemma lowerPhase_slit {k : ℤ} {x : ℂ} (w : LowerDomain k x) :
    actualPhaseInverse x w ∈ slitPlane :=
  actualPhaseInverse_maps_slit (Or.inr (by have := lower_domain_im w; linarith))
    (phaseInverse_annular_ready (lower_domain_size w)).1

lemma lowerPhase_theta {k : ℤ} {x : ℂ} (w : LowerDomain k x) :
    infinityTheta x (actualPhaseInverse x w) = w :=
  actualPhaseInverse_identity_slit (Or.inr (by have := lower_domain_im w; linarith))
    (phaseInverse_annular_ready (lower_domain_size w)).1

lemma lowerPhase_hasDerivAt {k : ℤ} {x : ℂ} (w : LowerDomain k x) :
    HasDerivAt (actualPhaseInverse x) (deriv (actualPhaseInverse x) w) (w : ℂ) :=
  (actualPhaseInverse_analytic_slit (Or.inr (by have := lower_domain_im w; linarith))
    (phaseInverse_annular_ready (lower_domain_size w)).1).differentiableAt.hasDerivAt

lemma lowerPhase_deriv_mul {k : ℤ} {x : ℂ} (w : LowerDomain k x) :
    deriv (actualPhaseInverse x) w *
      (2 * branchRoot (actualPhaseInverse x w) ^ 3 +
        x / (2 * branchRoot (actualPhaseInverse x w))) = 1 := by
  have hr := phaseInverse_annular_ready (lower_domain_size w)
  have hs : (w : ℂ) ∈ slitPlane := Or.inr (by have := lower_domain_im w; linarith)
  have hlow := phaseTheta_derivative_lower_slit hs hr.1 hr.2.2.2
  have hp : 2 * branchRoot (actualPhaseInverse x w) ^ 3 +
      x / (2 * branchRoot (actualPhaseInverse x w)) ≠ 0 :=
    norm_pos_iff.mp ((pow_pos (zero_lt_one.trans hr.2.2.1) 3).trans_le hlow)
  rw [(actualPhaseInverse_hasDerivAt_slit hs hr.1).deriv, inv_mul_cancel₀ hp]

lemma lowerPhase_F5_det_ne_zero {k : ℤ} {x : ℂ} (w : LowerDomain k x) :
    Matrix.det (infinityF5 k x (actualPhaseInverse x w)) ≠ 0 := by
  have hi := (infinityF5_inverse_tail
    (phaseInverse_annular_ready (lower_domain_size w)).2.1).1
  have hd := congrArg Matrix.det hi
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro hzero
  rw [hzero, mul_zero] at hd
  exact zero_ne_one hd

/-- Literal G(lambda) F5(lambda) W(w) exp(w sigma3), using the actual lower W. -/
def actualLowerPhaseMatrix (k : ℤ) (x w : ℂ) : Mat2 :=
  actualGF k x (actualPhaseInverse x w) *
    lowerAmbient k x (actualLowerMatrix k x) w * phaseDiagonal w

/-- Genuine pulled same-actual-A equation at EVERY point of the actual upper half-plane. -/
theorem actualLowerPhaseMatrix_hasDerivAt (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    HasDerivAt (actualLowerPhaseMatrix k x)
      (deriv (actualPhaseInverse x) w •
        (actualLaxA k (actualPhaseInverse x w) x * actualLowerPhaseMatrix k x w)) (w : ℂ) := by
  have hlam := lowerPhase_hasDerivAt w
  have hH := (actualGF_hasDerivAt k x (lowerPhase_slit w)).scomp (w : ℂ) hlam
  have hW := actualLowerMatrix_hasDerivAt k x w
  have hprod := mat2_hasDerivAt_mul (mat2_hasDerivAt_mul hH hW)
    (phaseDiagonal_hasDerivAt (w : ℂ))
  apply hprod.congr_deriv
  have hidentity := mat2_gauge_commutator_identity
    (A := actualLaxA k (actualPhaseInverse x w) x)
    (H := actualGF k x (actualPhaseInverse x w))
    (HD := actualGFDerivative k x (actualPhaseInverse x w))
    (S := sigma3) (Z := actualLowerMatrix k x w)
    (E := infinityR5 k x (actualPhaseInverse x w)) (T := phaseDiagonal w)
    (lowerPhase_deriv_mul w)
    (actualGF_normal_form (lowerPhase_slit w) (lowerPhase_F5_det_ne_zero w))
  simpa only [Function.comp_def, actualLowerPhaseMatrix, pulledPhaseResidual,
    lowerAmbient_apply] using hidentity

lemma lowerHolomorphicDomain_convex (k : ℤ) (x : ℂ) :
    Convex ℝ (lowerHolomorphicDomain k x) :=
  (convex_Ioi (verticalRadius k x)).linear_preimage (-Complex.imLm)

def lowerMatrixBasePoint (k : ℤ) (x : ℂ) : LowerDomain k x :=
  ⟨-(((verticalRadius k x + 1 : ℝ) : ℂ) * I), by simp⟩

def actualLowerPhaseCoefficient (k : ℤ) (x w : ℂ) : Mat2 :=
  actualSpectralAdj k x (actualPhaseInverse x w) * actualLowerPhaseMatrix k x w

def actualLowerCoefficient (k : ℤ) (x : ℂ) : Mat2 :=
  actualLowerPhaseCoefficient k x (lowerMatrixBasePoint k x)

lemma actualLowerPhaseCoefficient_hasDerivAt_zero (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    HasDerivAt (actualLowerPhaseCoefficient k x) 0 (w : ℂ) := by
  have hAdj := (actualSpectralAdj_hasDerivAt k x (actualPhaseInverse x w)).scomp
    (w : ℂ) (lowerPhase_hasDerivAt w)
  have hY := actualLowerPhaseMatrix_hasDerivAt k x w
  apply (mat2_hasDerivAt_mul hAdj hY).congr_deriv
  simp only [Function.comp_def, smul_mul_assoc, mul_smul_comm, neg_mul, mul_assoc,
    smul_neg, neg_add_cancel]

/-- True open convex-domain constancy, with the actual supplied point i(R+1). -/
lemma actualLowerPhaseCoefficient_constant (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    actualLowerPhaseCoefficient k x w = actualLowerCoefficient k x := by
  have hd : DifferentiableOn ℂ (actualLowerPhaseCoefficient k x) (lowerHolomorphicDomain k x) := by
    intro v hv
    have h := actualLowerPhaseCoefficient_hasDerivAt_zero k x ⟨v, hv⟩
    exact h.differentiableAt.differentiableWithinAt
  have hz : (lowerHolomorphicDomain k x).EqOn (deriv (actualLowerPhaseCoefficient k x)) 0 :=
    fun v hv => (actualLowerPhaseCoefficient_hasDerivAt_zero k x ⟨v, hv⟩).deriv
  exact (lowerHolomorphicDomain_isOpen k x).is_const_of_deriv_eq_zero
    (lowerHolomorphicDomain_convex k x).isPreconnected hd hz
    w.property (lowerMatrixBasePoint k x).property

def actualLowerEntireMatrix (k : ℤ) (x lam : ℂ) : Mat2 :=
  actualSpectralPsi k x lam * actualLowerCoefficient k x

lemma actualLowerEntireMatrix_hasDerivAt (k : ℤ) (x lam : ℂ) :
    HasDerivAt (actualLowerEntireMatrix k x)
      (actualLaxA k lam x * actualLowerEntireMatrix k x lam) lam := by
  convert! mat2_hasDerivAt_mul (actualSpectralPsi_hasDerivAt k x lam)
    (hasDerivAt_const lam (actualLowerCoefficient k x)) using 1
  simp only [actualLowerEntireMatrix, mul_zero, add_zero, mul_assoc]

lemma actualLowerEntireMatrix_entire (k : ℤ) (x : ℂ) :
    AnalyticOnNhd ℂ (actualLowerEntireMatrix k x) univ := by
  have hd : Differentiable ℂ (actualLowerEntireMatrix k x) :=
    fun lam => (actualLowerEntireMatrix_hasDerivAt k x lam).differentiableAt
  exact hd.differentiableOn.analyticOnNhd isOpen_univ

lemma actualLowerEntireMatrix_zero (k : ℤ) (x : ℂ) :
    actualLowerEntireMatrix k x 0 = actualLowerCoefficient k x := by
  simp only [actualLowerEntireMatrix, actualSpectralPsi_zero, one_mul]

/-- Matching holds at EVERY w in Omega, not merely the base point. -/
theorem actualLowerEntireMatrix_matches (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    actualLowerEntireMatrix k x (actualPhaseInverse x w) = actualLowerPhaseMatrix k x w := by
  have hc := actualLowerPhaseCoefficient_constant k x w
  have hm := congrArg (fun M : Mat2 => actualSpectralPsi k x (actualPhaseInverse x w) * M) hc
  rw [actualLowerPhaseCoefficient, ← mul_assoc, actualSpectralPsi_mul_adj, one_mul] at hm
  exact hm.symm

lemma actualLowerEntireMatrix_det_factor (k : ℤ) (x lam : ℂ) :
    Matrix.det (actualLowerEntireMatrix k x lam) = Matrix.det (actualLowerCoefficient k x) := by
  simp only [actualLowerEntireMatrix, Matrix.det_mul, actualSpectralPsi_det_one, one_mul]

lemma actualLowerPhaseMatrix_det (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    Matrix.det (actualLowerPhaseMatrix k x w) =
      -Matrix.det (infinityF5 k x (actualPhaseInverse x w)) *
        Matrix.det (actualLowerMatrix k x w) := by
  simp only [actualLowerPhaseMatrix, actualGF, Matrix.det_mul, lowerAmbient_apply,
    branchGauge_det (slitPlane_ne_zero (lowerPhase_slit w)), phaseDiagonal_det]
  ring

lemma actualLowerCoefficient_det_formula (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    Matrix.det (actualLowerCoefficient k x) =
      -Matrix.det (infinityF5 k x (actualPhaseInverse x w)) *
        Matrix.det (actualLowerMatrix k x w) := by
  rw [← actualLowerEntireMatrix_det_factor k x (actualPhaseInverse x w),
    actualLowerEntireMatrix_matches k x w, actualLowerPhaseMatrix_det]

lemma actualLowerCoefficient_det_ne_zero (k : ℤ) (x : ℂ) :
    Matrix.det (actualLowerCoefficient k x) ≠ 0 := by
  rw [actualLowerCoefficient_det_formula k x (lowerMatrixBasePoint k x)]
  exact mul_ne_zero (neg_ne_zero.mpr (lowerPhase_F5_det_ne_zero _))
    (actualLowerMatrix_det_ne_zero k x _)

lemma lowerPhase_norm_lower {k : ℤ} {x : ℂ} (w : LowerDomain k x) :
    ‖(w : ℂ)‖ ^ (2 / 5 : ℝ) / 4 ≤ ‖actualPhaseInverse x w‖ := by
  have hb := actualPhaseInverse_norm_bounds
    (phaseInverse_annular_ready (lower_domain_size w)).1
  rw [phaseScale_norm_power (w : ℂ) 2] at hb
  have hp : ‖(w : ℂ)‖ ^ (2 / 5 : ℝ) ≤
      (5 / 4 * ‖(w : ℂ)‖) ^ (2 / 5 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) (by nlinarith [norm_nonneg (w : ℂ)]) (by norm_num)
  linarith [hb.1]

lemma lowerPhase_norm_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (fun w : LowerDomain k x => ‖actualPhaseInverse x w‖)
      (comap (fun w : LowerDomain k x => ‖(w : ℂ)‖) atTop) atTop := by
  have hn : Tendsto (fun w : LowerDomain k x => ‖(w : ℂ)‖)
      (comap (fun w : LowerDomain k x => ‖(w : ℂ)‖) atTop) atTop := tendsto_comap
  have hp0 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp hn
  have hp := hp0.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  exact tendsto_atTop_mono (fun w => lowerPhase_norm_lower w) hp

lemma lowerPhase_root_norm_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (fun w : LowerDomain k x => ‖branchRoot (actualPhaseInverse x w)‖)
      (comap (fun w : LowerDomain k x => ‖(w : ℂ)‖) atTop) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [(lowerPhase_norm_tendsto k x).eventually
    (eventually_ge_atTop ((max b 0 + 1) ^ 2))] with w hw
  have he := branchRoot_norm_sq (actualPhaseInverse x w)
  have hpos : 0 < max b 0 + 1 := by linarith [le_max_right b 0]
  nlinarith [norm_nonneg (branchRoot (actualPhaseInverse x w)), le_max_left b 0]

/-- The actual finite-Laurent F5 tends to I along the SAME nonempty whole-domain filter. -/
lemma lowerPhase_F5_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (fun w : LowerDomain k x => infinityF5 k x (actualPhaseInverse x w))
      (comap (fun w : LowerDomain k x => ‖(w : ℂ)‖) atTop) (𝓝 (1 : Mat2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    ((lowerPhase_root_norm_tendsto k x).const_div_atTop (infinityFBound k x))
  apply Eventually.of_forall
  intro w
  exact infinityF5_sub_one_bound
    (infinityTail_large (phaseInverse_annular_ready (lower_domain_size w)).2.1).1

/-- Exact -1 is obtained from the actual F5 and W limits, not assumed for either factor. -/
theorem actualLowerCoefficient_det (k : ℤ) (x : ℂ) :
    Matrix.det (actualLowerCoefficient k x) = -1 := by
  let f : Filter (LowerDomain k x) :=
    comap (fun w : LowerDomain k x => ‖(w : ℂ)‖) atTop
  have : NeBot f := lower_norm_filter_neBot k x
  have hdet : Continuous (fun M : Mat2 => Matrix.det M) := continuous_id.matrix_det
  have hF : Tendsto (fun w : LowerDomain k x =>
      Matrix.det (infinityF5 k x (actualPhaseInverse x w))) f (𝓝 1) := by
    simpa only [f, Function.comp_def, Matrix.det_one] using
      hdet.continuousAt.tendsto.comp (lowerPhase_F5_tendsto k x)
  have hW : Tendsto (fun w : LowerDomain k x => Matrix.det (actualLowerMatrix k x w))
      f (𝓝 1) := by
    simpa only [f, Function.comp_def, Matrix.det_one] using
      hdet.continuousAt.tendsto.comp (actualLowerMatrix_tendsto k x)
  have hlimit : Tendsto (fun _w : LowerDomain k x =>
      Matrix.det (actualLowerCoefficient k x)) f (𝓝 (-1 : ℂ)) := by
    have ht := hF.neg.mul hW
    have heq : (fun w : LowerDomain k x =>
        -Matrix.det (infinityF5 k x (actualPhaseInverse x w)) *
          Matrix.det (actualLowerMatrix k x w)) =ᶠ[f]
        (fun _w : LowerDomain k x => Matrix.det (actualLowerCoefficient k x)) :=
      Eventually.of_forall fun w => (actualLowerCoefficient_det_formula k x w).symm
    simpa only [neg_mul, one_mul] using ht.congr' heq
  have hconstant : Tendsto (fun _w : LowerDomain k x =>
      Matrix.det (actualLowerCoefficient k x)) f
      (𝓝 (Matrix.det (actualLowerCoefficient k x))) := tendsto_const_nhds
  exact tendsto_nhds_unique hconstant hlimit

theorem actualLowerEntireMatrix_det (k : ℤ) (x lam : ℂ) :
    Matrix.det (actualLowerEntireMatrix k x lam) = -1 := by
  rw [actualLowerEntireMatrix_det_factor, actualLowerCoefficient_det]

def actualLowerEntireMatrixInverse (k : ℤ) (x lam : ℂ) : Mat2 :=
  -Matrix.adjugate (actualLowerEntireMatrix k x lam)

lemma actualLowerEntireMatrix_inverse (k : ℤ) (x lam : ℂ) :
    actualLowerEntireMatrixInverse k x lam * actualLowerEntireMatrix k x lam = 1 ∧
      actualLowerEntireMatrix k x lam * actualLowerEntireMatrixInverse k x lam = 1 := by
  constructor
  · simp [actualLowerEntireMatrixInverse, neg_mul, Matrix.adjugate_mul, actualLowerEntireMatrix_det]
  · simp [actualLowerEntireMatrixInverse, mul_neg, Matrix.mul_adjugate, actualLowerEntireMatrix_det]

def normalizedLowerEntireMatrix (k : ℤ) (x : ℂ) (w : LowerDomain k x) : Mat2 :=
  infinityF5Inv k x (actualPhaseInverse x w) * branchGaugeInv (actualPhaseInverse x w) *
    actualLowerEntireMatrix k x (actualPhaseInverse x w) * phaseDiagonal (-(w : ℂ))

/-- The actual entire matrix has EXACTLY the original whole-domain Volterra normalization. -/
lemma normalizedLowerEntireMatrix_eq (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    normalizedLowerEntireMatrix k x w = actualLowerMatrix k x w := by
  have hInv : (infinityF5Inv k x (actualPhaseInverse x w) *
      branchGaugeInv (actualPhaseInverse x w)) * actualGF k x (actualPhaseInverse x w) = 1 := by
    unfold actualGF
    rw [mul_assoc, ← mul_assoc (branchGaugeInv (actualPhaseInverse x w)),
      (branchGauge_inverse (slitPlane_ne_zero (lowerPhase_slit w))).1, one_mul,
      (infinityF5Inv_inverse (lowerPhase_F5_det_ne_zero w)).1]
  rw [normalizedLowerEntireMatrix, actualLowerEntireMatrix_matches,
    actualLowerPhaseMatrix, lowerAmbient_apply]
  calc
    _ = ((infinityF5Inv k x (actualPhaseInverse x w) *
        branchGaugeInv (actualPhaseInverse x w)) * actualGF k x (actualPhaseInverse x w)) *
        actualLowerMatrix k x w * (phaseDiagonal w * phaseDiagonal (-(w : ℂ))) := by
      noncomm_ring
    _ = _ := by rw [hInv, (phaseDiagonal_inverse w).1, one_mul, mul_one]


end WP.Analysis.PainleveLowerActual
