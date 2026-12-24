import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualHorizontalRecessiveColumn
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualEntireRecessiveRayColumn

/-! Actual same-A coefficient comparison for the horizontal recessive column. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveCommonColumnActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayActual
open PainleveRayColumnActual PainleveVerticalActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma rightPhase_slit {k : ℤ} {x : ℂ} (w : RightDomain k x) :
    actualPhaseInverse x w ∈ slitPlane :=
  actualPhaseInverse_maps_slit (Or.inl (right_domain_re w))
    (phaseInverse_annular_ready (right_domain_size w)).1

lemma rightPhase_hasDerivAt {k : ℤ} {x : ℂ} (w : RightDomain k x) :
    HasDerivAt (actualPhaseInverse x) (deriv (actualPhaseInverse x) w) (w : ℂ) :=
  (actualPhaseInverse_analytic_slit (Or.inl (right_domain_re w))
    (phaseInverse_annular_ready (right_domain_size w)).1).differentiableAt.hasDerivAt

lemma rightPhase_deriv_mul {k : ℤ} {x : ℂ} (w : RightDomain k x) :
    deriv (actualPhaseInverse x) w *
      (2 * branchRoot (actualPhaseInverse x w) ^ 3 +
        x / (2 * branchRoot (actualPhaseInverse x w))) = 1 := by
  have hr := phaseInverse_annular_ready (right_domain_size w)
  have hs : (w : ℂ) ∈ slitPlane := Or.inl (right_domain_re w)
  have hlow := phaseTheta_derivative_lower_slit hs hr.1 hr.2.2.2
  have hp : 2 * branchRoot (actualPhaseInverse x w) ^ 3 +
      x / (2 * branchRoot (actualPhaseInverse x w)) ≠ 0 :=
    norm_pos_iff.mp ((pow_pos (zero_lt_one.trans hr.2.2.1) 3).trans_le hlow)
  rw [(actualPhaseInverse_hasDerivAt_slit hs hr.1).deriv, inv_mul_cancel₀ hp]

lemma rightPhase_F5_det_ne_zero {k : ℤ} {x : ℂ} (w : RightDomain k x) :
    Matrix.det (infinityF5 k x (actualPhaseInverse x w)) ≠ 0 := by
  have hi := (infinityF5_inverse_tail
    (phaseInverse_annular_ready (right_domain_size w)).2.1).1
  have hd := congrArg Matrix.det hi
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro hzero
  rw [hzero, mul_zero] at hd
  exact zero_ne_one hd

lemma rightGrowth_split (v : Vec2) : rightGrowth v = v + sigma3 *ᵥ v := by
  ext i
  fin_cases i <;> simp [rightGrowth, sigma3, dotProduct, Fin.sum_univ_two]
  ring

def actualRightSpectral (k : ℤ) (x w : ℂ) : Vec2 :=
  Complex.exp (-w) • (actualGF k x (actualPhaseInverse x w) *ᵥ
    rightAmbient k x (actualRightColumn k x) w)

lemma actualRightSpectral_hasDerivAt (k : ℤ) (x : ℂ) (w : RightDomain k x) :
    HasDerivAt (actualRightSpectral k x)
      (deriv (actualPhaseInverse x) w •
        (actualLaxA k (actualPhaseInverse x w) x *ᵥ actualRightSpectral k x w)) (w : ℂ) := by
  have hG := (actualGF_hasDerivAt k x (rightPhase_slit w)).scomp
    (w : ℂ) (rightPhase_hasDerivAt w)
  have hH := actualRightColumn_hasDerivAt k x w
  have he := (hasDerivAt_id (w : ℂ)).neg.cexp
  apply (he.smul (mat2_vec_hasDerivAt_complex hG hH)).congr_deriv
  let a := deriv (actualPhaseInverse x) w
  let p := 2 * branchRoot (actualPhaseInverse x w) ^ 3 +
    x / (2 * branchRoot (actualPhaseInverse x w))
  let G := actualGF k x (actualPhaseInverse x w)
  let GD := actualGFDerivative k x (actualPhaseInverse x w)
  let E := infinityR5 k x (actualPhaseInverse x w)
  let A := actualLaxA k (actualPhaseInverse x w) x
  let v := actualRightColumn k x w
  have hn : A * G = GD + G * (p • sigma3 + E) :=
    actualGF_normal_form (rightPhase_slit w) (rightPhase_F5_det_ne_zero w)
  have ha : a * p = 1 := rightPhase_deriv_mul w
  have hm : a • (A * G) = a • GD + G * sigma3 + G * (a • E) := by
    rw [hn, mul_add, smul_add, smul_add, mul_smul_comm, smul_smul, ha, one_smul,
      mul_smul_comm]
    abel
  have hvec := congrArg (fun M : Mat2 => M *ᵥ v) hm
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at hvec
  have hnormal : (a • GD) *ᵥ v + G *ᵥ (rightGrowth v + (a • E) *ᵥ v) - G *ᵥ v =
      a • (A *ᵥ (G *ᵥ v)) := by
    calc
      _ = a • (GD *ᵥ v) + G *ᵥ (sigma3 *ᵥ v) + G *ᵥ (a • (E *ᵥ v)) := by
        rw [rightGrowth_split]
        simp only [Matrix.mulVec_add, Matrix.smul_mulVec]
        abel
      _ = _ := hvec.symm
  simp only [actualRightSpectral, Function.comp_def, rightAmbient_apply]
  change Complex.exp (-↑w) • ((a • GD) *ᵥ v + G *ᵥ
    (rightGrowth v + (a • E) *ᵥ v)) +
      (Complex.exp (-↑w) * -1) • (G *ᵥ v) =
    a • (A *ᵥ (Complex.exp (-↑w) • (G *ᵥ v)))
  rw [Matrix.mulVec_smul, smul_comm a (Complex.exp (-↑w))]
  rw [mul_neg_one, neg_smul, ← sub_eq_add_neg, ← smul_sub, hnormal]

def rightBasePoint (k : ℤ) (x : ℂ) : RightDomain k x :=
  ⟨((verticalRadius k x + 1 : ℝ) : ℂ), by simp⟩

def actualRightPhaseCoefficient (k : ℤ) (x w : ℂ) : Vec2 :=
  actualSpectralAdj k x (actualPhaseInverse x w) *ᵥ actualRightSpectral k x w

def actualRightCoefficient (k : ℤ) (x : ℂ) : Vec2 :=
  actualRightPhaseCoefficient k x (rightBasePoint k x)

lemma actualRightPhaseCoefficient_hasDerivAt_zero (k : ℤ) (x : ℂ) (w : RightDomain k x) :
    HasDerivAt (actualRightPhaseCoefficient k x) 0 (w : ℂ) := by
  have hAdj := (actualSpectralAdj_hasDerivAt k x (actualPhaseInverse x w)).scomp
    (w : ℂ) (rightPhase_hasDerivAt w)
  have hY := actualRightSpectral_hasDerivAt k x w
  apply (mat2_vec_hasDerivAt_complex hAdj hY).congr_deriv
  simp only [Function.comp_def, neg_mul, Matrix.smul_mulVec, Matrix.neg_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_neg, neg_add_cancel]

lemma actualRightPhaseCoefficient_constant (k : ℤ) (x : ℂ) (w : RightDomain k x) :
    actualRightPhaseCoefficient k x w = actualRightCoefficient k x := by
  have hd : DifferentiableOn ℂ (actualRightPhaseCoefficient k x) (rightHolomorphicDomain k x) :=
    fun v hv => (actualRightPhaseCoefficient_hasDerivAt_zero k x ⟨v, hv⟩).differentiableAt
      |>.differentiableWithinAt
  have hz : (rightHolomorphicDomain k x).EqOn (deriv (actualRightPhaseCoefficient k x)) 0 :=
    fun v hv => (actualRightPhaseCoefficient_hasDerivAt_zero k x ⟨v, hv⟩).deriv
  have hc : Convex ℝ (rightHolomorphicDomain k x) :=
    (convex_Ioi (verticalRadius k x)).linear_preimage Complex.reLm
  exact (rightHolomorphicDomain_isOpen k x).is_const_of_deriv_eq_zero hc.isPreconnected hd hz
    w.property (rightBasePoint k x).property

def actualEntireRightColumn (k : ℤ) (x lam : ℂ) : Vec2 :=
  actualSpectralPsi k x lam *ᵥ actualRightCoefficient k x

lemma actualEntireRightColumn_matches (k : ℤ) (x : ℂ) (w : RightDomain k x) :
    actualEntireRightColumn k x (actualPhaseInverse x w) = actualRightSpectral k x w := by
  have hc := actualRightPhaseCoefficient_constant k x w
  have hm := congrArg (fun v : Vec2 => actualSpectralPsi k x (actualPhaseInverse x w) *ᵥ v) hc
  rw [actualRightPhaseCoefficient, Matrix.mulVec_mulVec,
    actualSpectralPsi_mul_adj, Matrix.one_mulVec] at hm
  exact hm.symm

def rightFrameCoefficient (k : ℤ) (x : ℂ) : Vec2 :=
  actualEntireMatrixInverse k x 0 *ᵥ actualRightCoefficient k x

lemma actualEntireRightColumn_frame (k : ℤ) (x lam : ℂ) :
    actualEntireRightColumn k x lam = actualEntireMatrix k x lam *ᵥ rightFrameCoefficient k x := by
  have hC : actualVerticalCoefficient k x * actualEntireMatrixInverse k x 0 = 1 := by
    simpa only [actualEntireMatrix_zero] using (actualEntireMatrix_inverse k x 0).2
  simp only [actualEntireRightColumn, actualEntireMatrix, rightFrameCoefficient,
    Matrix.mulVec_mulVec, mul_assoc, hC, mul_one]

lemma rightGF_inverse {k : ℤ} {x : ℂ} (w : RightDomain k x) :
    (infinityF5Inv k x (actualPhaseInverse x w) * branchGaugeInv (actualPhaseInverse x w)) *
      actualGF k x (actualPhaseInverse x w) = 1 := by
  unfold actualGF
  rw [mul_assoc, ← mul_assoc (branchGaugeInv (actualPhaseInverse x w)),
    (branchGauge_inverse (slitPlane_ne_zero (rightPhase_slit w))).1, one_mul,
    (infinityF5Inv_inverse (rightPhase_F5_det_ne_zero w)).1]

lemma scaled_phaseDiagonal_mulVec (w : ℂ) (q : Vec2) :
    Complex.exp w • (phaseDiagonal w *ᵥ q) = ![Complex.exp (2 * w) * q 0, q 1] := by
  have hpp : Complex.exp w * Complex.exp w = Complex.exp (2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hpm : Complex.exp w * Complex.exp (-w) = 1 := by rw [← Complex.exp_add]; simp
  ext i
  fin_cases i <;> simp [phaseDiagonal, dotProduct, Fin.sum_univ_two, ← mul_assoc, hpp, hpm]

lemma actualRightColumn_overlap (k : ℤ) (x : ℂ) (w : RightDomain k x)
    (hw : verticalRadius k x < (w : ℂ).im) :
    actualRightColumn k x w = actualVerticalMatrix k x ⟨w, hw⟩ *ᵥ
      ![Complex.exp (2 * (w : ℂ)) * rightFrameCoefficient k x 0, rightFrameCoefficient k x 1] := by
  have he := actualEntireRightColumn_frame k x (actualPhaseInverse x w)
  rw [actualEntireRightColumn_matches, actualEntireMatrix_matches k x ⟨w, hw⟩,
    actualRightSpectral, actualPhaseMatrix, verticalAmbient_apply, rightAmbient_apply] at he
  have hh := congrArg (fun v : Vec2 => Complex.exp (w : ℂ) •
    ((infinityF5Inv k x (actualPhaseInverse x w) *
      branchGaugeInv (actualPhaseInverse x w)) *ᵥ v)) he
  have hpm : Complex.exp (w : ℂ) * Complex.exp (-(w : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  simp only [Matrix.mulVec_smul, smul_smul, hpm, one_smul,
    Matrix.mulVec_mulVec, ← mul_assoc, rightGF_inverse, one_mul, Matrix.one_mulVec] at hh
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, scaled_phaseDiagonal_mulVec] at hh
  exact hh

def horizontalOverlapPoint (k : ℤ) (x : ℂ) (t : ℝ) : ℂ :=
  ((verticalRadius k x + 1 + max 0 t : ℝ) : ℂ) + ((verticalRadius k x + 1 : ℝ) : ℂ) * I

lemma horizontalOverlapPoint_right (k : ℤ) (x : ℂ) (t : ℝ) :
    verticalRadius k x < (horizontalOverlapPoint k x t).re := by
  simp only [horizontalOverlapPoint, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
    add_zero]
  linarith [le_max_left (0 : ℝ) t]

lemma horizontalOverlapPoint_upper (k : ℤ) (x : ℂ) (t : ℝ) :
    verticalRadius k x < (horizontalOverlapPoint k x t).im := by
  simp [horizontalOverlapPoint]

lemma horizontalOverlapPoint_re_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (fun t : ℝ => (horizontalOverlapPoint k x t).re) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with t ht
  have hR := (verticalRadius_bounds k x).1
  have hM := le_max_right (0 : ℝ) t
  simp only [horizontalOverlapPoint, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
    add_zero]
  linarith

lemma horizontalOverlapPoint_norm_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (fun t : ℝ => ‖horizontalOverlapPoint k x t‖) atTop atTop := by
  exact tendsto_atTop_mono (fun t => (le_abs_self _).trans (abs_re_le_norm _))
    (horizontalOverlapPoint_re_tendsto k x)

lemma exp_negative_double_tendsto {f : ℝ → ℂ}
    (hf : Tendsto (fun t => (f t).re) atTop atTop) :
    Tendsto (fun t => Complex.exp (-2 * f t)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := Real.tendsto_exp_atBot.comp (hf.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  simpa only [Function.comp_def, Complex.norm_exp, Complex.mul_re,
    show (-2 : ℂ).re = -2 by norm_num, show (-2 : ℂ).im = 0 by norm_num,
    zero_mul, sub_zero] using ht

/-- Actual constant coefficients are selected by the genuine horizontal overlap limits. -/
lemma rightFrameCoefficient_eq_rayUnit (k : ℤ) (x : ℂ) : rightFrameCoefficient k x = rayUnit := by
  let q := rightFrameCoefficient k x
  let v (t : ℝ) : VerticalDomain k x :=
    ⟨horizontalOverlapPoint k x t, horizontalOverlapPoint_upper k x t⟩
  let r (t : ℝ) : RightDomain k x :=
    ⟨horizontalOverlapPoint k x t, horizontalOverlapPoint_right k x t⟩
  let W (t : ℝ) := actualVerticalMatrix k x (v t)
  let H (t : ℝ) := actualRightColumn k x (r t)
  let e (t : ℝ) := Complex.exp (-2 * horizontalOverlapPoint k x t)
  have hW : Tendsto W atTop (𝓝 (1 : Mat2)) :=
    (actualVerticalMatrix_tendsto k x).comp
      (tendsto_comap_iff.mpr (horizontalOverlapPoint_norm_tendsto k x))
  have hH : Tendsto H atTop (𝓝 rayUnit) :=
    (actualRightColumn_tendsto k x).comp
      (tendsto_comap_iff.mpr (horizontalOverlapPoint_norm_tendsto k x))
  have he : Tendsto e atTop (𝓝 0) :=
    exp_negative_double_tendsto (horizontalOverlapPoint_re_tendsto k x)
  have hWentry (i j : Fin 2) : Tendsto (fun t => W t i j) atTop (𝓝 ((1 : Mat2) i j)) :=
    ((continuous_apply j).tendsto _).comp (((continuous_apply i).tendsto _).comp hW)
  have hHentry (i : Fin 2) : Tendsto (fun t => H t i) atTop (𝓝 (rayUnit i)) :=
    ((continuous_apply i).tendsto _).comp hH
  have hEq (t : ℝ) : H t = W t *ᵥ
      ![Complex.exp (2 * horizontalOverlapPoint k x t) * q 0, q 1] :=
    actualRightColumn_overlap k x (r t) (horizontalOverlapPoint_upper k x t)
  have hEq0 (t : ℝ) : e t * H t 0 = W t 0 0 * q 0 + e t * W t 0 1 * q 1 := by
    have hh := congrArg (fun z : Vec2 => z 0) (hEq t)
    have hInv : e t * Complex.exp (2 * horizontalOverlapPoint k x t) = 1 := by
      dsimp [e]
      rw [← Complex.exp_add]
      ring_nf
      exact Complex.exp_zero
    have hh0 : H t 0 = W t 0 0 * (Complex.exp (2 * horizontalOverlapPoint k x t) * q 0) +
        W t 0 1 * q 1 := by simpa [dotProduct, Fin.sum_univ_two] using hh
    rw [hh0]
    calc
      _ = (e t * Complex.exp (2 * horizontalOverlapPoint k x t)) * W t 0 0 * q 0 +
        e t * W t 0 1 * q 1 := by ring
      _ = _ := by rw [hInv, one_mul]
  have hL : Tendsto (fun t => e t * H t 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using he.mul (hHentry 0)
  have hR : Tendsto (fun t => W t 0 0 * q 0 + e t * W t 0 1 * q 1) atTop (𝓝 (q 0)) := by
    simpa only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      one_mul, zero_mul, add_zero] using
      ((hWentry 0 0).mul_const (q 0)).add ((he.mul (hWentry 0 1)).mul_const (q 1))
  have hq0 : q 0 = 0 := tendsto_nhds_unique hR (hL.congr (fun t => hEq0 t))
  have hEq1 (t : ℝ) : H t 1 = W t 1 1 * q 1 := by
    have hh := congrArg (fun z : Vec2 => z 1) (hEq t)
    simpa [dotProduct, Fin.sum_univ_two, hq0] using hh
  have hq1 : q 1 = 1 := by
    have hR1 : Tendsto (fun t => W t 1 1 * q 1) atTop (𝓝 (q 1)) := by
      simpa only [Matrix.one_apply_eq, one_mul] using (hWentry 1 1).mul_const (q 1)
    have hL1 : Tendsto (fun t => W t 1 1 * q 1) atTop (𝓝 (1 : ℂ)) := by
      simpa only [rayUnit, Matrix.cons_val_one, Matrix.cons_val_zero] using
        (hHentry 1).congr (fun t => hEq1 t)
    exact tendsto_nhds_unique hR1 hL1
  ext i
  fin_cases i
  · exact hq0
  · exact hq1

/-- The independently constructed right-domain column is the SAME entire-frame second column. -/
theorem actualEntireRightColumn_eq_frame (k : ℤ) (x lam : ℂ) :
    actualEntireRightColumn k x lam = actualEntireMatrix k x lam *ᵥ rayUnit := by
  rw [actualEntireRightColumn_frame, rightFrameCoefficient_eq_rayUnit]

lemma actualEntireMatrix_second_positive_ray (k : ℤ) (x : ℂ) :
    ∀ᶠ r : ℝ in atTop, actualEntireMatrix k x (r : ℂ) *ᵥ rayUnit =
      Complex.exp (-infinityTheta x r) • (actualGF k x (r : ℂ) *ᵥ
        rightAmbient k x (actualRightColumn k x) (infinityTheta x r)) := by
  filter_upwards [actualPhaseInverse_positive_ray_eventually x,
    (positive_ray_theta_re_tendsto x).eventually_gt_atTop (verticalRadius k x)] with r hr hw
  have he := actualEntireRightColumn_matches k x (⟨infinityTheta x r, hw⟩ : RightDomain k x)
  rw [actualEntireRightColumn_eq_frame, hr] at he
  simpa only [actualRightSpectral, hr] using he

lemma actualRightColumn_positive_phase_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (fun r : ℝ => rightAmbient k x (actualRightColumn k x) (infinityTheta x r))
      atTop (𝓝 rayUnit) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hNorm : Tendsto (fun r : ℝ => ‖infinityTheta x r‖) atTop atTop :=
    tendsto_atTop_mono (fun r => (le_abs_self _).trans (abs_re_le_norm _))
      (positive_ray_theta_re_tendsto x)
  have hpow : Tendsto (fun r : ℝ => ‖infinityTheta x r‖ ^ (-1 / 5 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hNorm
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (by simpa only [mul_zero] using hpow.const_mul (24 * phaseResidualBound k x))
  filter_upwards [(positive_ray_theta_re_tendsto x).eventually_gt_atTop (verticalRadius k x)]
    with r hr
  let w : RightDomain k x := ⟨infinityTheta x r, hr⟩
  rw [show infinityTheta x r = (w : ℂ) from rfl, rightAmbient_apply]
  exact actualRightColumn_tail_bound k x w

def columnWedge (v z : Vec2) : ℂ := v 0 * z 1 - v 1 * z 0

lemma columnWedge_mulVec (M : Mat2) (v z : Vec2) :
    columnWedge (M *ᵥ v) (M *ᵥ z) = Matrix.det M * columnWedge v z := by
  simp only [columnWedge, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

lemma columnWedge_smul (a : ℂ) (v z : Vec2) :
    columnWedge (a • v) (a • z) = a ^ 2 * columnWedge v z := by
  simp only [columnWedge, Pi.smul_apply, smul_eq_mul]
  ring

lemma columnWedge_norm_le (v z : Vec2) : ‖columnWedge v z‖ ≤ 2 * ‖v‖ * ‖z‖ := by
  calc
    _ ≤ ‖v 0 * z 1‖ + ‖v 1 * z 0‖ := norm_sub_le _ _
    _ ≤ ‖v‖ * ‖z‖ + ‖v‖ * ‖z‖ := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul (norm_le_pi_norm v 0) (norm_le_pi_norm z 1)
        (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (norm_le_pi_norm v 1) (norm_le_pi_norm z 0) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

lemma infinityF5_det_norm_le_two {k : ℤ} {x lam : ℂ}
    (hlam : infinityTailRadius k x ≤ ‖lam‖) : ‖Matrix.det (infinityF5 k x lam)‖ ≤ 2 := by
  obtain ⟨ht, hlarge⟩ := infinityTail_large hlam
  have hr : 0 < ‖branchRoot lam‖ := zero_lt_one.trans_le ht
  have hs : ‖infinityF5 k x lam - 1‖ ≤ 1 / 8 := by
    apply (infinityF5_sub_one_bound ht).trans
    apply (div_le_iff₀ hr).mpr
    linarith
  have hd := mat2_det_close_one hs
  have hn := norm_sub_norm_le (Matrix.det (infinityF5 k x lam)) (1 : ℂ)
  rw [norm_one] at hn
  linarith

def rayFrameCoefficient (k : ℤ) (x : ℂ) : Vec2 :=
  actualEntireMatrixInverse k x 0 *ᵥ actualRayCoefficient k x

lemma actualEntireRayColumn_frame (k : ℤ) (x lam : ℂ) :
    actualEntireRayColumn k x lam = actualEntireMatrix k x lam *ᵥ rayFrameCoefficient k x := by
  have hC : actualVerticalCoefficient k x * actualEntireMatrixInverse k x 0 = 1 := by
    simpa only [actualEntireMatrix_zero] using (actualEntireMatrix_inverse k x 0).2
  simp only [actualEntireRayColumn, actualEntireMatrix, rayFrameCoefficient,
    Matrix.mulVec_mulVec, mul_assoc, hC, mul_one]

lemma rayFrameCoefficient_wronskian (k : ℤ) (x lam : ℂ) :
    columnWedge (actualEntireMatrix k x lam *ᵥ rayUnit) (actualEntireRayColumn k x lam) =
      rayFrameCoefficient k x 0 := by
  rw [actualEntireRayColumn_frame, columnWedge_mulVec, actualEntireMatrix_det]
  simp [columnWedge, rayUnit]

/-- Constant Wronskian vanishes by genuine positive-ray exponential decay. -/
lemma rayFrameCoefficient_first_zero (k : ℤ) (x : ℂ) : rayFrameCoefficient k x 0 = 0 := by
  have hbound : ∀ᶠ r : ℝ in atTop, ‖rayFrameCoefficient k x 0‖ ≤
      16 * Real.exp (-2 * (infinityTheta x r).re) := by
    filter_upwards [actualEntireMatrix_second_positive_ray k x,
      (positive_ray_theta_re_tendsto x).eventually_gt_atTop (verticalRadius k x),
      eventually_gt_atTop (rayRadius k x)] with r hY hw hr
    have hr0 := (rayRadius_pos k x).trans hr
    let w : RightDomain k x := ⟨infinityTheta x r, hw⟩
    let v := actualRightColumn k x w
    let z := actualRayColumn k x r
    have hW := rayFrameCoefficient_wronskian k x (r : ℂ)
    rw [hY, actualEntireRayColumn_matches hr, actualSpectralRay] at hW
    have hamb : rightAmbient k x (actualRightColumn k x) (infinityTheta x r) = v :=
      rightAmbient_apply (actualRightColumn k x) w
    rw [hamb, columnWedge_smul, columnWedge_mulVec] at hW
    have hv : ‖v‖ ≤ 2 :=
      ((actualRightColumn k x).norm_coe_le_norm w).trans (actualRightColumn_norm k x)
    have hz : ‖z‖ ≤ 2 :=
      (rayExtend_norm k x (actualRayFixedPoint k x) r).trans (actualRayFixedPoint_norm k x)
    have hdet : ‖Matrix.det (infinityF5 k x (r : ℂ))‖ ≤ 2 :=
      infinityF5_det_norm_le_two ((rayRadius_tail k x).trans
        (by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr.le))
    have hwedge : ‖columnWedge v z‖ ≤ 8 := by
      apply (columnWedge_norm_le v z).trans
      nlinarith [norm_nonneg v, norm_nonneg z]
    have hexp : ‖Complex.exp (-infinityTheta x r)‖ ^ 2 =
        Real.exp (-2 * (infinityTheta x r).re) := by
      rw [Complex.norm_exp, Complex.neg_re, pow_two, ← Real.exp_add]
      congr 1
      ring
    calc
      _ = ‖Complex.exp (-infinityTheta x r)‖ ^ 2 *
          ‖Matrix.det (infinityF5 k x (r : ℂ))‖ * ‖columnWedge v z‖ := by
        rw [← hW, norm_mul, norm_mul, norm_pow, actualGF, Matrix.det_mul,
          branchGauge_det (Complex.ofReal_ne_zero.mpr hr0.ne'), neg_one_mul, norm_neg]
        rw [mul_assoc]
      _ ≤ Real.exp (-2 * (infinityTheta x r).re) * 2 * 8 := by
        rw [hexp]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hdet (Real.exp_pos _).le)
          hwedge (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (by norm_num))
      _ = _ := by ring
  have hdecay : Tendsto (fun r : ℝ => 16 * Real.exp (-2 * (infinityTheta x r).re))
      atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_atBot.comp
      ((positive_ray_theta_re_tendsto x).const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
    simpa only [Function.comp_def, mul_zero] using ht.const_mul 16
  have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hdecay hbound
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

lemma rayFrameCoefficient_eq_rayUnit (k : ℤ) (x : ℂ) : rayFrameCoefficient k x = rayUnit := by
  let q := rayFrameCoefficient k x
  have hq0 : q 0 = 0 := rayFrameCoefficient_first_zero k x
  have hvec : q = q 1 • rayUnit := by
    ext i
    fin_cases i
    · simpa [rayUnit] using hq0
    · simp [rayUnit]
  have hproportion (lam : ℂ) : actualEntireRayColumn k x lam =
      q 1 • (actualEntireMatrix k x lam *ᵥ rayUnit) := by
    rw [actualEntireRayColumn_frame]
    change actualEntireMatrix k x lam *ᵥ q = _
    nth_rw 1 [hvec]
    rw [Matrix.mulVec_smul]
  have hEq : ∀ᶠ r : ℝ in atTop, normalizedEntireRayColumn k x r =
      q 1 • rightAmbient k x (actualRightColumn k x) (infinityTheta x r) := by
    filter_upwards [actualEntireMatrix_second_positive_ray k x,
      actualPhaseInverse_positive_ray_eventually x,
      (positive_ray_theta_re_tendsto x).eventually_gt_atTop (verticalRadius k x)]
      with r hY hRev hw
    let w : RightDomain k x := ⟨infinityTheta x r, hw⟩
    have hi := rightGF_inverse w
    rw [hRev] at hi
    have he : Complex.exp (infinityTheta x r) * Complex.exp (-infinityTheta x r) = 1 := by
      rw [← Complex.exp_add]
      simp
    rw [normalizedEntireRayColumn, hproportion, hY, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [smul_smul]
    have hscalar : Complex.exp (infinityTheta x r) *
        (q 1 * Complex.exp (-infinityTheta x r)) = q 1 := by
      calc
        _ = q 1 * (Complex.exp (infinityTheta x r) *
          Complex.exp (-infinityTheta x r)) := by ring
        _ = _ := by rw [he, mul_one]
    rw [hscalar, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
  have hlim := (actualRightColumn_positive_phase_tendsto k x).const_smul (q 1)
  have hEqLimit : rayUnit = q 1 • rayUnit :=
    tendsto_nhds_unique ((normalizedEntireRayColumn_tendsto k x).congr' hEq) hlim
  have hq1 : q 1 = 1 := by
    have hh := congrArg (fun v : Vec2 => v 1) hEqLimit
    simpa [rayUnit] using hh.symm
  change q = rayUnit
  calc
    q = q 1 • rayUnit := hvec
    _ = rayUnit := by rw [hq1, one_smul]

/-- The original positive-ray entire column equals the SAME vertical frame second column. -/
theorem actual_common_entire_recessive_column (k : ℤ) (x lam : ℂ) :
    actualEntireRayColumn k x lam = actualEntireMatrix k x lam *ᵥ rayUnit := by
  rw [actualEntireRayColumn_frame, rayFrameCoefficient_eq_rayUnit]

end WP.Analysis.PainleveCommonColumnActual
