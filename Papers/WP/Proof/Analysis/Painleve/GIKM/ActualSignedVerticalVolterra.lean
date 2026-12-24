import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCommonEntireRecessiveColumn

/-! The actual negative-direction matrix Volterra operator, with frozen upper objects. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveLowerActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayActual
open PainleveRayColumnActual PainleveVerticalActual PainleveCommonColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma lower_norm_lower {w : ℂ} {s : ℝ} (hw : 0 ≤ -w.im) (hs : 0 ≤ s) :
    ‖w‖ ≤ ‖w - (s : ℂ) * I‖ ∧ s ≤ ‖w - (s : ℂ) * I‖ ∧
      -w.im + s ≤ ‖w - (s : ℂ) * I‖ := by
  have hh := vertical_norm_lower (w := -w) (by simpa using hw) hs
  simpa only [show -w + (s : ℂ) * I = -(w - (s : ℂ) * I) by ring,
    norm_neg, Complex.neg_im] using hh

lemma lower_power_integrable {w : ℂ} (hw : 0 < -w.im) :
    IntegrableOn (fun s : ℝ => ‖w - (s : ℂ) * I‖ ^ (-6 / 5 : ℝ)) (Ioi 0) := by
  have hh := vertical_power_integrable (w := -w) (by simpa using hw)
  have he (s : ℝ) : ‖-w + (s : ℂ) * I‖ = ‖w - (s : ℂ) * I‖ := by
    rw [show -w + (s : ℂ) * I = -(w - (s : ℂ) * I) by ring, norm_neg]
  simpa only [he, norm_neg] using hh

lemma lower_power_integral {w : ℂ} (hw : 0 < -w.im) :
    (∫ s : ℝ in Ioi 0, ‖w - (s : ℂ) * I‖ ^ (-6 / 5 : ℝ)) ≤
      6 * ‖w‖ ^ (-1 / 5 : ℝ) := by
  have hh := vertical_power_integral (w := -w) (by simpa using hw)
  have he (s : ℝ) : ‖-w + (s : ℂ) * I‖ = ‖w - (s : ℂ) * I‖ := by
    rw [show -w + (s : ℂ) * I = -(w - (s : ℂ) * I) by ring, norm_neg]
  simpa only [he, norm_neg] using hh

abbrev LowerDomain (k : ℤ) (x : ℂ) := {w : ℂ // verticalRadius k x < -w.im}
abbrev LowerSpace (k : ℤ) (x : ℂ) := BoundedContinuousFunction (LowerDomain k x) Mat2

def lowerShift (k : ℤ) (x : ℂ) (w : LowerDomain k x) (s : ℝ) : LowerDomain k x :=
  ⟨w - (max 0 s : ℝ) * I, by
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
    linarith [w.property, le_max_left (0 : ℝ) s]⟩

lemma lowerShift_eq {k : ℤ} {x : ℂ} (w : LowerDomain k x) {s : ℝ} (hs : 0 ≤ s) :
    (lowerShift k x w s : ℂ) = (w : ℂ) - (s : ℂ) * I := by
  simp only [lowerShift, max_eq_right hs]

lemma lowerShift_continuous (k : ℤ) (x : ℂ) :
    Continuous (fun p : LowerDomain k x × ℝ => lowerShift k x p.1 p.2) := by
  apply Continuous.subtype_mk
  fun_prop [lowerShift]

lemma lower_domain_im {k : ℤ} {x : ℂ} (w : LowerDomain k x) : 0 < -(w : ℂ).im :=
  (verticalRadius_bounds k x).1.trans w.property

lemma lower_domain_size {k : ℤ} {x : ℂ} (w : LowerDomain k x) :
    phaseInverseRadius k x < ‖(w : ℂ)‖ :=
  (verticalRadius_bounds k x).2.trans_lt
    (w.property.trans_le ((neg_le_abs _).trans (abs_im_le_norm _)))

lemma lowerResidual_continuous (k : ℤ) (x : ℂ) :
    Continuous (fun w : LowerDomain k x => pulledPhaseResidual k x w) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  exact (pulledPhaseResidual_analytic_slit
    (Or.inr (by have := lower_domain_im w; linarith)) (lower_domain_size w)).continuousAt.comp
    continuous_subtype_val.continuousAt

def lowerGreenTerm (k : ℤ) (x : ℂ) (z : LowerSpace k x)
    (w : LowerDomain k x) (s : ℝ) : Mat2 :=
  verticalConjugate (-s) (pulledPhaseResidual k x (lowerShift k x w s) *
    z (lowerShift k x w s))

def lowerGreenIntegral (k : ℤ) (x : ℂ) (z : LowerSpace k x)
    (w : LowerDomain k x) : Mat2 := ∫ s : ℝ in Ioi 0, lowerGreenTerm k x z w s

def lowerVolterraValue (k : ℤ) (x : ℂ) (z : LowerSpace k x)
    (w : LowerDomain k x) : Mat2 := 1 + I • lowerGreenIntegral k x z w

lemma lowerGreenTerm_continuous (k : ℤ) (x : ℂ) (z : LowerSpace k x) :
    Continuous (fun p : LowerDomain k x × ℝ => lowerGreenTerm k x z p.1 p.2) := by
  have hS := lowerShift_continuous k x
  have hR := (lowerResidual_continuous k x).comp hS
  have hZ := z.continuous.comp hS
  have hL : Continuous (fun s : ℝ => verticalLeft (-s)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> fun_prop [verticalLeft]
  have hE : Continuous (fun s : ℝ => verticalRight (-s)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> fun_prop [verticalRight]
  exact ((hL.comp continuous_snd).mul (hR.mul hZ)).mul (hE.comp continuous_snd)

lemma lowerGreenTerm_norm {k : ℤ} {x : ℂ} (z : LowerSpace k x)
    (w : LowerDomain k x) {s : ℝ} (hs : 0 ≤ s) :
    ‖lowerGreenTerm k x z w s‖ ≤ 2 * phaseResidualBound k x * ‖z‖ *
      ‖(w : ℂ) - (s : ℂ) * I‖ ^ (-6 / 5 : ℝ) := by
  let v := lowerShift k x w s
  have hB := pulledPhaseResidual_bound_slit
    (Or.inr (by have := lower_domain_im v; linarith)) (lower_domain_size v)
  rw [lowerGreenTerm, verticalConjugate_norm]
  calc
    _ ≤ 2 * ‖pulledPhaseResidual k x v‖ * ‖z v‖ := mat2_norm_mul_le _ _
    _ ≤ 2 * (phaseResidualBound k x * ‖(v : ℂ)‖ ^ (-6 / 5 : ℝ)) * ‖z‖ := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num))
        (z.norm_coe_le_norm v) (norm_nonneg _)
      exact mul_nonneg (by norm_num) (mul_nonneg (phaseResidualBound_nonneg k x)
        (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by rw [show (v : ℂ) = (w : ℂ) - (s : ℂ) * I from lowerShift_eq w hs]; ring

lemma lowerGreenTerm_integrable {k : ℤ} {x : ℂ} (z : LowerSpace k x)
    (w : LowerDomain k x) : IntegrableOn (lowerGreenTerm k x z w) (Ioi 0) := by
  apply ((lower_power_integrable (lower_domain_im w)).const_mul
    (2 * phaseResidualBound k x * ‖z‖)).mono'
  · exact ((lowerGreenTerm_continuous k x z).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact lowerGreenTerm_norm z w hs.le

lemma lowerGreenIntegral_norm {k : ℤ} {x : ℂ} (z : LowerSpace k x)
    (w : LowerDomain k x) : ‖lowerGreenIntegral k x z w‖ ≤
      12 * phaseResidualBound k x * ‖z‖ * ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) := by
  have hc : 0 ≤ 2 * phaseResidualBound k x * ‖z‖ := by
    exact mul_nonneg (mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x)) (norm_nonneg _)
  calc
    _ ≤ ∫ s : ℝ in Ioi 0, (2 * phaseResidualBound k x * ‖z‖) *
        ‖(w : ℂ) - (s : ℂ) * I‖ ^ (-6 / 5 : ℝ) := by
      apply norm_integral_le_of_norm_le
        ((lower_power_integrable (lower_domain_im w)).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact lowerGreenTerm_norm z w hs.le
    _ = (2 * phaseResidualBound k x * ‖z‖) *
        (∫ s : ℝ in Ioi 0, ‖(w : ℂ) - (s : ℂ) * I‖ ^ (-6 / 5 : ℝ)) := integral_const_mul _ _
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (lower_power_integral (lower_domain_im w)) hc
      convert! h using 1
      ring

lemma lowerGreenTerm_uniform_bound {k : ℤ} {x : ℂ} (z : LowerSpace k x)
    (w : LowerDomain k x) {s : ℝ} (hs : 0 ≤ s) :
    ‖lowerGreenTerm k x z w s‖ ≤ (2 * phaseResidualBound k x * ‖z‖) *
      (s + verticalRadius k x) ^ (-6 / 5 : ℝ) := by
  apply (lowerGreenTerm_norm z w hs).trans
  apply mul_le_mul_of_nonneg_left
  · apply Real.rpow_le_rpow_of_nonpos
    · linarith [(verticalRadius_bounds k x).1]
    · have h := (lower_norm_lower (lower_domain_im w).le hs).2.2
      linarith [w.property]
    · norm_num
  · exact mul_nonneg (mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x)) (norm_nonneg _)

/-- Actual parameter-integral continuity on the ENTIRE BCF domain. -/
lemma lowerVolterraValue_continuous (k : ℤ) (x : ℂ) (z : LowerSpace k x) :
    Continuous (lowerVolterraValue k x z) := by
  have hJ := lowerGreenTerm_continuous k x z
  have hsC (w : LowerDomain k x) : Continuous (fun s : ℝ => lowerGreenTerm k x z w s) := by
    have hp : Continuous (fun s : ℝ => (w, s)) := continuous_const.prodMk continuous_id
    convert! hJ.comp hp using 1
  have hwC (s : ℝ) : Continuous (fun w : LowerDomain k x => lowerGreenTerm k x z w s) := by
    have hp : Continuous (fun w : LowerDomain k x => (w, s)) :=
      continuous_id.prodMk continuous_const
    convert! hJ.comp hp using 1
  have hIntegral : Continuous (fun w : LowerDomain k x =>
      ∫ s : ℝ, lowerGreenTerm k x z w s ∂(volume.restrict (Ioi 0))) := by
    apply continuous_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun (w : LowerDomain k x) (s : ℝ) => lowerGreenTerm k x z w s)
      (bound := fun s => (2 * phaseResidualBound k x * ‖z‖) *
        (s + verticalRadius k x) ^ (-6 / 5 : ℝ))
    · exact fun w => (hsC w).aestronglyMeasurable
    · intro w
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact lowerGreenTerm_uniform_bound z w hs.le
    · exact (integrableOn_add_rpow_Ioi_of_lt (a := (-6 / 5 : ℝ))
        (m := verticalRadius k x) (by norm_num)
        (by linarith [(verticalRadius_bounds k x).1] : -verticalRadius k x < 0)).const_mul _
    · exact Eventually.of_forall hwC
  convert! (continuous_const : Continuous (fun _ : LowerDomain k x => (1 : Mat2))).add
    ((continuous_const : Continuous (fun _ : LowerDomain k x => (I : ℂ))).smul hIntegral)
    using 1

lemma lowerGreenIntegral_sub (k : ℤ) (x : ℂ) (z y : LowerSpace k x)
    (w : LowerDomain k x) : lowerGreenIntegral k x (z - y) w =
      lowerGreenIntegral k x z w - lowerGreenIntegral k x y w := by
  have he : lowerGreenTerm k x (z - y) w = fun s =>
      lowerGreenTerm k x z w s - lowerGreenTerm k x y w s := by
    funext s
    simp only [lowerGreenTerm, BoundedContinuousFunction.sub_apply, mul_sub,
      verticalConjugate_sub]
  rw [lowerGreenIntegral, he, integral_sub (lowerGreenTerm_integrable z w)
    (lowerGreenTerm_integrable y w)]
  rfl

lemma lowerVolterraValue_sub (k : ℤ) (x : ℂ) (z y : LowerSpace k x)
    (w : LowerDomain k x) : lowerVolterraValue k x z w - lowerVolterraValue k x y w =
      I • lowerGreenIntegral k x (z - y) w := by
  rw [lowerVolterraValue, lowerVolterraValue, lowerGreenIntegral_sub, smul_sub]
  abel

lemma lowerGreenIntegral_half_bound {k : ℤ} {x : ℂ} (z : LowerSpace k x)
    (w : LowerDomain k x) : ‖lowerGreenIntegral k x z w‖ ≤ ‖z‖ / 2 := by
  have hR := (verticalRadius_bounds k x).1
  have hw : verticalRadius k x ≤ ‖(w : ℂ)‖ :=
    w.property.le.trans ((neg_le_abs _).trans (abs_im_le_norm _))
  have hp := Real.rpow_le_rpow_of_nonpos hR hw (by norm_num : (-1 / 5 : ℝ) ≤ 0)
  have hC : 0 ≤ 12 * phaseResidualBound k x :=
    mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x)
  have hc : 12 * phaseResidualBound k x * verticalRadius k x ^ (-1 / 5 : ℝ) ≤ 1 / 2 := by
    have hB := verticalRadius_budget k x
    nlinarith
  calc
    _ ≤ 12 * phaseResidualBound k x * ‖z‖ * ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) :=
      lowerGreenIntegral_norm z w
    _ ≤ 12 * phaseResidualBound k x * ‖z‖ * verticalRadius k x ^ (-1 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg hC (norm_nonneg z))
    _ = (12 * phaseResidualBound k x * verticalRadius k x ^ (-1 / 5 : ℝ)) * ‖z‖ := by ring
    _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul, mul_comm (‖z‖)] using
      mul_le_mul_of_nonneg_right hc (norm_nonneg z)

lemma lowerVolterraValue_norm {k : ℤ} {x : ℂ} (z : LowerSpace k x)
    (w : LowerDomain k x) : ‖lowerVolterraValue k x z w‖ ≤ 1 + ‖z‖ / 2 := by
  apply (norm_add_le _ _).trans
  rw [norm_one, norm_smul, Complex.norm_I, one_mul]
  exact add_le_add le_rfl (lowerGreenIntegral_half_bound z w)

def lowerVolterraOperator (k : ℤ) (x : ℂ) (z : LowerSpace k x) : LowerSpace k x :=
  BoundedContinuousFunction.ofNormedAddCommGroup (lowerVolterraValue k x z)
    (lowerVolterraValue_continuous k x z) (1 + ‖z‖ / 2) (lowerVolterraValue_norm z)

lemma lowerVolterraOperator_norm (k : ℤ) (x : ℂ) (z : LowerSpace k x) :
    ‖lowerVolterraOperator k x z‖ ≤ 1 + ‖z‖ / 2 := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  exact lowerVolterraValue_norm z

lemma lowerVolterraOperator_sub_norm (k : ℤ) (x : ℂ) (z y : LowerSpace k x) :
    ‖lowerVolterraOperator k x z - lowerVolterraOperator k x y‖ ≤ ‖z - y‖ / 2 := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro w
  change ‖lowerVolterraValue k x z w - lowerVolterraValue k x y w‖ ≤ _
  rw [lowerVolterraValue_sub, norm_smul, Complex.norm_I, one_mul]
  exact lowerGreenIntegral_half_bound (z - y) w

/-- Real Banach contraction on the ACTUAL complete BCF space of FULL matrices. -/
theorem lowerVolterraOperator_contracting (k : ℤ) (x : ℂ) :
    ContractingWith (1 / 2 : ℝ≥0) (lowerVolterraOperator k x) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro z y
  simpa [dist_eq_norm, div_eq_mul_inv, mul_comm] using lowerVolterraOperator_sub_norm k x z y

def actualLowerMatrix (k : ℤ) (x : ℂ) : LowerSpace k x :=
  ContractingWith.fixedPoint (lowerVolterraOperator k x)
    (lowerVolterraOperator_contracting k x)

lemma actualLowerMatrix_isFixedPt (k : ℤ) (x : ℂ) :
    lowerVolterraOperator k x (actualLowerMatrix k x) = actualLowerMatrix k x :=
  (lowerVolterraOperator_contracting k x).fixedPoint_isFixedPt

lemma actualLowerMatrix_norm (k : ℤ) (x : ℂ) : ‖actualLowerMatrix k x‖ ≤ 2 := by
  have h := lowerVolterraOperator_norm k x (actualLowerMatrix k x)
  rw [actualLowerMatrix_isFixedPt] at h
  linarith

lemma actualLowerMatrix_equation (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    actualLowerMatrix k x w = 1 + I • (∫ s : ℝ in Ioi 0,
      verticalConjugate (-s) (pulledPhaseResidual k x (lowerShift k x w s) *
        actualLowerMatrix k x (lowerShift k x w s))) := by
  have he := congrArg (fun z : LowerSpace k x => z w) (actualLowerMatrix_isFixedPt k x)
  exact he.symm

lemma actualLowerMatrix_tail_bound (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    ‖actualLowerMatrix k x w - 1‖ ≤ 24 * phaseResidualBound k x *
      ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) := by
  rw [actualLowerMatrix_equation]
  have he (M : Mat2) : 1 + I • M - 1 = I • M := by abel
  rw [he, norm_smul, Complex.norm_I, one_mul]
  apply (lowerGreenIntegral_norm (actualLowerMatrix k x) w).trans
  have hC : 0 ≤ 12 * phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have h := mul_le_mul_of_nonneg_left (actualLowerMatrix_norm k x) hC
  convert! h using 1 <;> ring


def lowerHolomorphicDomain (k : ℤ) (x : ℂ) : Set ℂ :=
  {w | verticalRadius k x < -w.im}

lemma lowerHolomorphicDomain_isOpen (k : ℤ) (x : ℂ) :
    IsOpen (lowerHolomorphicDomain k x) :=
  isOpen_lt continuous_const Complex.continuous_im.neg

/-- Zero outside the actual domain, only to state ordinary complex differentiability on it. -/
def lowerAmbient (k : ℤ) (x : ℂ) (z : LowerSpace k x) (w : ℂ) : Mat2 :=
  if hw : verticalRadius k x < -w.im then z ⟨w, hw⟩ else 0

@[simp] lemma lowerAmbient_apply {k : ℤ} {x : ℂ} (z : LowerSpace k x)
    (w : LowerDomain k x) : lowerAmbient k x z (w : ℂ) = z w := by
  simp only [lowerAmbient, w.property, dite_true]

def lowerAmbientGreenTerm (k : ℤ) (x : ℂ) (z : LowerSpace k x)
    (w : ℂ) (s : ℝ) : Mat2 :=
  if hw : verticalRadius k x < -w.im then lowerGreenTerm k x z ⟨w, hw⟩ s else 0

@[simp] lemma lowerAmbientGreenTerm_apply {k : ℤ} {x : ℂ} (z : LowerSpace k x)
    (w : LowerDomain k x) (s : ℝ) :
    lowerAmbientGreenTerm k x z (w : ℂ) s = lowerGreenTerm k x z w s := by
  simp only [lowerAmbientGreenTerm, w.property, dite_true]

lemma lowerResidual_differentiableOn (k : ℤ) (x : ℂ) :
    DifferentiableOn ℂ (pulledPhaseResidual k x) (lowerHolomorphicDomain k x) := by
  intro w hw
  let v : LowerDomain k x := ⟨w, hw⟩
  have h := pulledPhaseResidual_analytic_slit
    (Or.inr (by have := lower_domain_im v; linarith)) (lower_domain_size v)
  exact h.differentiableAt.differentiableWithinAt

lemma lowerHolomorphicDomain_shift {k : ℤ} {x : ℂ} {w : ℂ}
    (hw : w ∈ lowerHolomorphicDomain k x) {s : ℝ} (hs : 0 ≤ s) :
    w - (s : ℂ) * I ∈ lowerHolomorphicDomain k x := by
  change verticalRadius k x < -w.im at hw
  change verticalRadius k x < -(w - (s : ℂ) * I).im
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
  linarith

lemma lowerAmbientGreenTerm_eq {k : ℤ} {x : ℂ} (z : LowerSpace k x)
    {w : ℂ} (hw : w ∈ lowerHolomorphicDomain k x) {s : ℝ} (hs : 0 ≤ s) :
    lowerAmbientGreenTerm k x z w s = verticalConjugate (-s)
      (pulledPhaseResidual k x (w - (s : ℂ) * I) *
        lowerAmbient k x z (w - (s : ℂ) * I)) := by
  let v : LowerDomain k x := ⟨w, hw⟩
  change lowerAmbientGreenTerm k x z (v : ℂ) s = _
  rw [lowerAmbientGreenTerm_apply, lowerGreenTerm]
  rw [← lowerAmbient_apply z (lowerShift k x v s), lowerShift_eq v hs]

lemma lowerAmbientGreenTerm_differentiableOn {k : ℤ} {x : ℂ} (z : LowerSpace k x)
    (hz : DifferentiableOn ℂ (lowerAmbient k x z) (lowerHolomorphicDomain k x))
    {s : ℝ} (hs : 0 ≤ s) :
    DifferentiableOn ℂ (fun w => lowerAmbientGreenTerm k x z w s)
      (lowerHolomorphicDomain k x) := by
  have hshift : DifferentiableOn ℂ (fun w : ℂ => w - (s : ℂ) * I)
      (lowerHolomorphicDomain k x) := differentiableOn_id.sub_const _
  have hmaps : MapsTo (fun w : ℂ => w - (s : ℂ) * I)
      (lowerHolomorphicDomain k x) (lowerHolomorphicDomain k x) :=
    fun _ hw => lowerHolomorphicDomain_shift hw hs
  have hR := (lowerResidual_differentiableOn k x).comp hshift hmaps
  have hZ := hz.comp hshift hmaps
  have hp := differentiableOn_mat2_mul
    (differentiableOn_mat2_mul (differentiableOn_const (c := verticalLeft (-s)))
      (differentiableOn_mat2_mul hR hZ))
    (differentiableOn_const (c := verticalRight (-s)))
  apply hp.congr
  intro w hw
  exact lowerAmbientGreenTerm_eq z hw hs

lemma lowerAmbientGreenTerm_aestronglyMeasurable (k : ℤ) (x : ℂ)
    (z : LowerSpace k x) (w : ℂ) :
    AEStronglyMeasurable (lowerAmbientGreenTerm k x z w) (volume.restrict (Ioi 0)) := by
  unfold lowerAmbientGreenTerm
  split_ifs with hw
  · exact ((lowerGreenTerm_continuous k x z).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact aestronglyMeasurable_const

/-- The true operator preserves holomorphy by its own global integrable bound. -/
theorem lowerVolterraOperator_holomorphic {k : ℤ} {x : ℂ} (z : LowerSpace k x)
    (hz : DifferentiableOn ℂ (lowerAmbient k x z) (lowerHolomorphicDomain k x)) :
    DifferentiableOn ℂ (lowerAmbient k x (lowerVolterraOperator k x z))
      (lowerHolomorphicDomain k x) := by
  have hhol : ∀ᵐ s : ℝ ∂(volume.restrict (Ioi 0)),
      DifferentiableOn ℂ (fun w => lowerAmbientGreenTerm k x z w s)
        (lowerHolomorphicDomain k x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact lowerAmbientGreenTerm_differentiableOn z hz hs.le
  have hbound : ∀ᵐ s : ℝ ∂(volume.restrict (Ioi 0)),
      ∀ w ∈ lowerHolomorphicDomain k x, ‖lowerAmbientGreenTerm k x z w s‖ ≤
        (2 * phaseResidualBound k x * ‖z‖) * (s + verticalRadius k x) ^ (-6 / 5 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs w hw
    change verticalRadius k x < -w.im at hw
    simpa only [lowerAmbientGreenTerm, hw, dite_true] using
      lowerGreenTerm_uniform_bound z (⟨w, hw⟩ : LowerDomain k x) hs.le
  have hint : IntegrableOn (fun s : ℝ => (2 * phaseResidualBound k x * ‖z‖) *
      (s + verticalRadius k x) ^ (-6 / 5 : ℝ)) (Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (a := (-6 / 5 : ℝ))
      (m := verticalRadius k x) (by norm_num)
      (by linarith [(verticalRadius_bounds k x).1] : -verticalRadius k x < 0)).const_mul _
  have hIntegral := differentiableOn_integral_of_holomorphic_dominated
    (lowerHolomorphicDomain_isOpen k x)
    (lowerAmbientGreenTerm_aestronglyMeasurable k x z) hhol hbound hint
  have hc : DifferentiableOn ℂ (fun _ : ℂ => (1 : Mat2))
      (lowerHolomorphicDomain k x) := differentiableOn_const _
  apply (hc.add (hIntegral.fun_const_smul I)).congr
  intro w hw
  change verticalRadius k x < -w.im at hw
  simp only [lowerAmbient, hw, dite_true]
  change lowerVolterraValue k x z ⟨w, hw⟩ = _
  simp only [lowerVolterraValue, lowerGreenIntegral]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _hs
  exact (lowerAmbientGreenTerm_apply z ⟨w, hw⟩ s).symm

def actualLowerIterate (k : ℤ) (x : ℂ) (n : ℕ) : LowerSpace k x :=
  (lowerVolterraOperator k x)^[n] (BoundedContinuousFunction.const _ (1 : Mat2))

lemma actualLowerIterate_holomorphic (k : ℤ) (x : ℂ) (n : ℕ) :
    DifferentiableOn ℂ (lowerAmbient k x (actualLowerIterate k x n))
      (lowerHolomorphicDomain k x) := by
  induction n with
  | zero =>
    apply (differentiableOn_const (c := (1 : Mat2))).congr
    intro w hw
    change verticalRadius k x < -w.im at hw
    simp only [actualLowerIterate, Function.iterate_zero, id_eq,
      lowerAmbient, hw, dite_true, BoundedContinuousFunction.const_apply]
  | succ n ih =>
    simpa only [actualLowerIterate, Function.iterate_succ_apply'] using
      lowerVolterraOperator_holomorphic (actualLowerIterate k x n) ih

lemma actualLowerIterate_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (actualLowerIterate k x) atTop (𝓝 (actualLowerMatrix k x)) :=
  (lowerVolterraOperator_contracting k x).tendsto_iterate_fixedPoint _

lemma actualLowerIterate_tendstoUniformlyOn (k : ℤ) (x : ℂ) :
    TendstoUniformlyOn (fun n => lowerAmbient k x (actualLowerIterate k x n))
      (lowerAmbient k x (actualLowerMatrix k x)) atTop
      (lowerHolomorphicDomain k x) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (actualLowerIterate_tendsto k x) ε hε]
    with n hn w hw
  let v : LowerDomain k x := ⟨w, hw⟩
  change dist (lowerAmbient k x (actualLowerMatrix k x) (v : ℂ))
    (lowerAmbient k x (actualLowerIterate k x n) (v : ℂ)) < ε
  rw [lowerAmbient_apply, lowerAmbient_apply, dist_comm]
  exact (BoundedContinuousFunction.dist_coe_le_dist v).trans_lt hn

/-- This is the actual negative-direction fixed point, holomorphic on its whole lower domain. -/
theorem actualLowerMatrix_holomorphic (k : ℤ) (x : ℂ) :
    DifferentiableOn ℂ (lowerAmbient k x (actualLowerMatrix k x))
      (lowerHolomorphicDomain k x) :=
  (actualLowerIterate_tendstoUniformlyOn k x).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (actualLowerIterate_holomorphic k x))
    (lowerHolomorphicDomain_isOpen k x)

lemma actualLowerMatrix_near_one (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    ‖actualLowerMatrix k x w - 1‖ ≤ 1 / 8 := by
  apply (actualLowerMatrix_tail_bound k x w).trans
  apply le_trans _ (verticalRadius_budget k x)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (verticalRadius_bounds k x).1
      (w.property.le.trans ((neg_le_abs _).trans (abs_im_le_norm _))) (by norm_num))
    (mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x))

lemma actualLowerMatrix_det_ne_zero (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    Matrix.det (actualLowerMatrix k x w) ≠ 0 := by
  have h := mat2_det_close_one (actualLowerMatrix_near_one k x w)
  intro hz
  norm_num [hz] at h

def actualLowerMatrixInverse (k : ℤ) (x : ℂ) (w : LowerDomain k x) : Mat2 :=
  (Matrix.det (actualLowerMatrix k x w))⁻¹ • Matrix.adjugate (actualLowerMatrix k x w)

lemma actualLowerMatrix_inverse (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    actualLowerMatrixInverse k x w * actualLowerMatrix k x w = 1 ∧
      actualLowerMatrix k x w * actualLowerMatrixInverse k x w = 1 := by
  have hd := actualLowerMatrix_det_ne_zero k x w
  constructor
  · simp only [actualLowerMatrixInverse, smul_mul_assoc, Matrix.adjugate_mul, smul_smul]
    rw [inv_mul_cancel₀ hd, one_smul]
  · simp only [actualLowerMatrixInverse, mul_smul_comm, Matrix.mul_adjugate, smul_smul]
    rw [inv_mul_cancel₀ hd, one_smul]

lemma lower_norm_unbounded (k : ℤ) (x : ℂ) (A : ℝ) :
    ∃ w : LowerDomain k x, A < ‖(w : ℂ)‖ := by
  obtain ⟨v, hv⟩ := vertical_norm_unbounded k x A
  let w : LowerDomain k x := ⟨-(v : ℂ), by simpa using v.property⟩
  exact ⟨w, by simpa only [w, norm_neg] using hv⟩

lemma lower_norm_filter_neBot (k : ℤ) (x : ℂ) :
    NeBot (comap (fun w : LowerDomain k x => ‖(w : ℂ)‖) atTop) := by
  apply comap_neBot
  intro s hs
  obtain ⟨A, hA⟩ := mem_atTop_sets.mp hs
  obtain ⟨w, hw⟩ := lower_norm_unbounded k x A
  exact ⟨w, hA _ hw.le⟩

/-- WHOLE matrix normalization at complex infinity in the actual upper half-plane. -/
theorem actualLowerMatrix_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (fun w : LowerDomain k x => actualLowerMatrix k x w)
      (comap (fun w : LowerDomain k x => ‖(w : ℂ)‖) atTop) (𝓝 (1 : Mat2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun w : LowerDomain k x => ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ))
      (comap (fun w : LowerDomain k x => ‖(w : ℂ)‖) atTop) (𝓝 0) := by
    have hn : Tendsto (fun w : LowerDomain k x => ‖(w : ℂ)‖)
        (comap (fun w : LowerDomain k x => ‖(w : ℂ)‖) atTop) atTop := tendsto_comap
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hn
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (by simpa only [mul_zero] using ht.const_mul (24 * phaseResidualBound k x))
  exact Eventually.of_forall (actualLowerMatrix_tail_bound k x)


end WP.Analysis.PainleveLowerActual
