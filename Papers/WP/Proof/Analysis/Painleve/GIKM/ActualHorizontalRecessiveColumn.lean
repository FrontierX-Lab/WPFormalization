import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualPositivePhaseInverseIdentification

/-! An actual right-half-plane recessive column from its complete BCF integral operator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveCommonColumnActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayActual PainleveVerticalActual
open scoped Topology NNReal Matrix.Norms.Elementwise

def rightDamp (s : ℝ) (v : Vec2) : Vec2 := ![Complex.exp (-2 * (s : ℂ)) * v 0, v 1]

lemma rightDamp_norm (s : ℝ) (hs : 0 ≤ s) (v : Vec2) : ‖rightDamp s v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  fin_cases i
  · change ‖Complex.exp (-2 * (s : ℂ)) * v 0‖ ≤ ‖v‖
    rw [norm_mul, Complex.norm_exp]
    have he : (-2 * (s : ℂ)).re ≤ 0 := by simpa using (by linarith : -2 * s ≤ 0)
    apply (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr he) (norm_nonneg _)).trans
    simpa only [one_mul] using norm_le_pi_norm v 0
  · exact norm_le_pi_norm v 1

lemma rightDamp_sub (s : ℝ) (v z : Vec2) :
    rightDamp s (v - z) = rightDamp s v - rightDamp s z := by
  ext i
  fin_cases i <;> simp [rightDamp, mul_sub]

lemma horizontal_power_integrable {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun s : ℝ => ‖w + (s : ℂ)‖ ^ (-6 / 5 : ℝ)) (Ioi 0) := by
  have hv : 0 < (w * I).im := by simpa using hw
  have he : (fun s : ℝ => ‖w * I + (s : ℂ) * I‖ ^ (-6 / 5 : ℝ)) =
      (fun s : ℝ => ‖w + (s : ℂ)‖ ^ (-6 / 5 : ℝ)) := by
    funext s
    rw [← add_mul, norm_mul, Complex.norm_I, mul_one]
  exact he ▸ vertical_power_integrable hv

lemma horizontal_power_integral {w : ℂ} (hw : 0 < w.re) :
    (∫ s : ℝ in Ioi 0, ‖w + (s : ℂ)‖ ^ (-6 / 5 : ℝ)) ≤
      6 * ‖w‖ ^ (-1 / 5 : ℝ) := by
  have hv : 0 < (w * I).im := by simpa using hw
  have hh := vertical_power_integral hv
  simp only [← add_mul, norm_mul, Complex.norm_I, mul_one] at hh
  exact hh

lemma horizontal_norm_lower {w : ℂ} {s : ℝ} (hw : 0 ≤ w.re) (hs : 0 ≤ s) :
    ‖w‖ ≤ ‖w + (s : ℂ)‖ ∧ s ≤ ‖w + (s : ℂ)‖ ∧
      w.re + s ≤ ‖w + (s : ℂ)‖ := by
  have hv : 0 ≤ (w * I).im := by simpa using hw
  have hh := vertical_norm_lower hv hs
  simpa only [← add_mul, norm_mul, Complex.norm_I, mul_one, Complex.mul_im,
    Complex.I_im, Complex.I_re, mul_zero, add_zero] using hh

abbrev RightDomain (k : ℤ) (x : ℂ) := {w : ℂ // verticalRadius k x < w.re}
abbrev RightSpace (k : ℤ) (x : ℂ) := BoundedContinuousFunction (RightDomain k x) Vec2

def rightShift (k : ℤ) (x : ℂ) (w : RightDomain k x) (s : ℝ) : RightDomain k x :=
  ⟨w + (max 0 s : ℝ), by
    simpa using lt_add_of_lt_of_nonneg w.property (le_max_left 0 s)⟩

lemma rightShift_eq {k : ℤ} {x : ℂ} (w : RightDomain k x) {s : ℝ} (hs : 0 ≤ s) :
    (rightShift k x w s : ℂ) = (w : ℂ) + (s : ℂ) := by
  simp only [rightShift, max_eq_right hs]

lemma rightShift_continuous (k : ℤ) (x : ℂ) :
    Continuous (fun p : RightDomain k x × ℝ => rightShift k x p.1 p.2) := by
  apply Continuous.subtype_mk
  fun_prop [rightShift]

lemma right_domain_re {k : ℤ} {x : ℂ} (w : RightDomain k x) : 0 < (w : ℂ).re :=
  (verticalRadius_bounds k x).1.trans w.property

lemma right_domain_size {k : ℤ} {x : ℂ} (w : RightDomain k x) :
    phaseInverseRadius k x < ‖(w : ℂ)‖ :=
  (verticalRadius_bounds k x).2.trans_lt
    (w.property.trans_le ((le_abs_self _).trans (abs_re_le_norm _)))

lemma rightResidual_continuous (k : ℤ) (x : ℂ) :
    Continuous (fun w : RightDomain k x => pulledPhaseResidual k x w) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  exact (pulledPhaseResidual_analytic_slit (Or.inl (right_domain_re w))
    (right_domain_size w)).continuousAt.comp continuous_subtype_val.continuousAt

def rightGreenTerm (k : ℤ) (x : ℂ) (z : RightSpace k x)
    (w : RightDomain k x) (s : ℝ) : Vec2 :=
  rightDamp s (pulledPhaseResidual k x (rightShift k x w s) *ᵥ z (rightShift k x w s))

def rightGreenIntegral (k : ℤ) (x : ℂ) (z : RightSpace k x)
    (w : RightDomain k x) : Vec2 := ∫ s : ℝ in Ioi 0, rightGreenTerm k x z w s

def rightVolterraValue (k : ℤ) (x : ℂ) (z : RightSpace k x)
    (w : RightDomain k x) : Vec2 := rayUnit - rightGreenIntegral k x z w

lemma rightGreenTerm_continuous (k : ℤ) (x : ℂ) (z : RightSpace k x) :
    Continuous (fun p : RightDomain k x × ℝ => rightGreenTerm k x z p.1 p.2) := by
  have hS := rightShift_continuous k x
  have hR := (rightResidual_continuous k x).comp hS
  have hZ := z.continuous.comp hS
  have hM : Continuous (fun p : RightDomain k x × ℝ =>
      pulledPhaseResidual k x (rightShift k x p.1 p.2) *ᵥ z (rightShift k x p.1 p.2)) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp ((continuous_apply i).comp hR)).mul
        ((continuous_apply j).comp hZ)
  apply continuous_pi
  intro i
  fin_cases i <;> fun_prop [rightGreenTerm, rightDamp]

lemma rightGreenTerm_norm {k : ℤ} {x : ℂ} (z : RightSpace k x)
    (w : RightDomain k x) {s : ℝ} (hs : 0 ≤ s) :
    ‖rightGreenTerm k x z w s‖ ≤ 2 * phaseResidualBound k x * ‖z‖ *
      ‖(w : ℂ) + (s : ℂ)‖ ^ (-6 / 5 : ℝ) := by
  let v := rightShift k x w s
  have hB := pulledPhaseResidual_bound_slit
    (Or.inl (right_domain_re v)) (right_domain_size v)
  apply (rightDamp_norm s hs _).trans
  calc
    _ ≤ 2 * ‖pulledPhaseResidual k x v‖ * ‖z v‖ := mat2_mulVec_bound _ _
    _ ≤ 2 * (phaseResidualBound k x * ‖(v : ℂ)‖ ^ (-6 / 5 : ℝ)) * ‖z‖ := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num))
        (z.norm_coe_le_norm v) (norm_nonneg _)
      exact mul_nonneg (by norm_num) (mul_nonneg (phaseResidualBound_nonneg k x)
        (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by rw [show (v : ℂ) = (w : ℂ) + (s : ℂ) from rightShift_eq w hs]; ring

lemma rightGreenTerm_integrable {k : ℤ} {x : ℂ} (z : RightSpace k x)
    (w : RightDomain k x) : IntegrableOn (rightGreenTerm k x z w) (Ioi 0) := by
  apply ((horizontal_power_integrable (right_domain_re w)).const_mul
    (2 * phaseResidualBound k x * ‖z‖)).mono'
  · exact ((rightGreenTerm_continuous k x z).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact rightGreenTerm_norm z w hs.le
lemma rightGreenIntegral_norm {k : ℤ} {x : ℂ} (z : RightSpace k x)
    (w : RightDomain k x) : ‖rightGreenIntegral k x z w‖ ≤
      12 * phaseResidualBound k x * ‖z‖ * ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) := by
  have hc : 0 ≤ 2 * phaseResidualBound k x * ‖z‖ := by
    exact mul_nonneg (mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x)) (norm_nonneg _)
  calc
    _ ≤ ∫ s : ℝ in Ioi 0, (2 * phaseResidualBound k x * ‖z‖) *
        ‖(w : ℂ) + (s : ℂ)‖ ^ (-6 / 5 : ℝ) := by
      apply norm_integral_le_of_norm_le
        ((horizontal_power_integrable (right_domain_re w)).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact rightGreenTerm_norm z w hs.le
    _ = (2 * phaseResidualBound k x * ‖z‖) *
        (∫ s : ℝ in Ioi 0, ‖(w : ℂ) + (s : ℂ)‖ ^ (-6 / 5 : ℝ)) := integral_const_mul _ _
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (horizontal_power_integral (right_domain_re w)) hc
      convert! h using 1
      ring

lemma rightGreenTerm_uniform_bound {k : ℤ} {x : ℂ} (z : RightSpace k x)
    (w : RightDomain k x) {s : ℝ} (hs : 0 ≤ s) :
    ‖rightGreenTerm k x z w s‖ ≤ (2 * phaseResidualBound k x * ‖z‖) *
      (s + verticalRadius k x) ^ (-6 / 5 : ℝ) := by
  apply (rightGreenTerm_norm z w hs).trans
  apply mul_le_mul_of_nonneg_left
  · apply Real.rpow_le_rpow_of_nonpos
    · linarith [(verticalRadius_bounds k x).1]
    · have h := (horizontal_norm_lower (right_domain_re w).le hs).2.2
      linarith [w.property]
    · norm_num
  · exact mul_nonneg (mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x)) (norm_nonneg _)

/-- Actual parameter-integral continuity on the ENTIRE BCF domain. -/
lemma rightVolterraValue_continuous (k : ℤ) (x : ℂ) (z : RightSpace k x) :
    Continuous (rightVolterraValue k x z) := by
  have hJ := rightGreenTerm_continuous k x z
  have hsC (w : RightDomain k x) : Continuous (fun s : ℝ => rightGreenTerm k x z w s) := by
    have hp : Continuous (fun s : ℝ => (w, s)) := continuous_const.prodMk continuous_id
    convert! hJ.comp hp using 1
  have hwC (s : ℝ) : Continuous (fun w : RightDomain k x => rightGreenTerm k x z w s) := by
    have hp : Continuous (fun w : RightDomain k x => (w, s)) :=
      continuous_id.prodMk continuous_const
    convert! hJ.comp hp using 1
  have hIntegral : Continuous (fun w : RightDomain k x =>
      ∫ s : ℝ, rightGreenTerm k x z w s ∂(volume.restrict (Ioi 0))) := by
    apply continuous_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun (w : RightDomain k x) (s : ℝ) => rightGreenTerm k x z w s)
      (bound := fun s => (2 * phaseResidualBound k x * ‖z‖) *
        (s + verticalRadius k x) ^ (-6 / 5 : ℝ))
    · exact fun w => (hsC w).aestronglyMeasurable
    · intro w
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact rightGreenTerm_uniform_bound z w hs.le
    · exact (integrableOn_add_rpow_Ioi_of_lt (a := (-6 / 5 : ℝ))
        (m := verticalRadius k x) (by norm_num)
        (by linarith [(verticalRadius_bounds k x).1] : -verticalRadius k x < 0)).const_mul _
    · exact Eventually.of_forall hwC
  exact (continuous_const : Continuous (fun _ : RightDomain k x => rayUnit)).sub hIntegral

lemma rightGreenIntegral_sub (k : ℤ) (x : ℂ) (z y : RightSpace k x)
    (w : RightDomain k x) : rightGreenIntegral k x (z - y) w =
      rightGreenIntegral k x z w - rightGreenIntegral k x y w := by
  have he : rightGreenTerm k x (z - y) w = fun s =>
      rightGreenTerm k x z w s - rightGreenTerm k x y w s := by
    funext s
    simp only [rightGreenTerm, BoundedContinuousFunction.sub_apply, Matrix.mulVec_sub,
      rightDamp_sub]
  rw [rightGreenIntegral, he, integral_sub (rightGreenTerm_integrable z w)
    (rightGreenTerm_integrable y w)]
  rfl

lemma rightVolterraValue_sub (k : ℤ) (x : ℂ) (z y : RightSpace k x)
    (w : RightDomain k x) : rightVolterraValue k x z w - rightVolterraValue k x y w =
      -rightGreenIntegral k x (z - y) w := by
  rw [rightVolterraValue, rightVolterraValue, rightGreenIntegral_sub]
  abel

lemma rightGreenIntegral_half_bound {k : ℤ} {x : ℂ} (z : RightSpace k x)
    (w : RightDomain k x) : ‖rightGreenIntegral k x z w‖ ≤ ‖z‖ / 2 := by
  have hR := (verticalRadius_bounds k x).1
  have hw : verticalRadius k x ≤ ‖(w : ℂ)‖ :=
    w.property.le.trans ((le_abs_self _).trans (abs_re_le_norm _))
  have hp := Real.rpow_le_rpow_of_nonpos hR hw (by norm_num : (-1 / 5 : ℝ) ≤ 0)
  have hC : 0 ≤ 12 * phaseResidualBound k x :=
    mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x)
  have hc : 12 * phaseResidualBound k x * verticalRadius k x ^ (-1 / 5 : ℝ) ≤ 1 / 2 := by
    have hB := verticalRadius_budget k x
    nlinarith
  calc
    _ ≤ 12 * phaseResidualBound k x * ‖z‖ * ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) :=
      rightGreenIntegral_norm z w
    _ ≤ 12 * phaseResidualBound k x * ‖z‖ * verticalRadius k x ^ (-1 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg hC (norm_nonneg z))
    _ = (12 * phaseResidualBound k x * verticalRadius k x ^ (-1 / 5 : ℝ)) * ‖z‖ := by ring
    _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul, mul_comm (‖z‖)] using
      mul_le_mul_of_nonneg_right hc (norm_nonneg z)

lemma rightVolterraValue_norm {k : ℤ} {x : ℂ} (z : RightSpace k x)
    (w : RightDomain k x) : ‖rightVolterraValue k x z w‖ ≤ 1 + ‖z‖ / 2 := by
  apply (norm_sub_le _ _).trans
  rw [rayUnit_norm]
  exact add_le_add le_rfl (rightGreenIntegral_half_bound z w)

def rightVolterraOperator (k : ℤ) (x : ℂ) (z : RightSpace k x) : RightSpace k x :=
  BoundedContinuousFunction.ofNormedAddCommGroup (rightVolterraValue k x z)
    (rightVolterraValue_continuous k x z) (1 + ‖z‖ / 2) (rightVolterraValue_norm z)

lemma rightVolterraOperator_norm (k : ℤ) (x : ℂ) (z : RightSpace k x) :
    ‖rightVolterraOperator k x z‖ ≤ 1 + ‖z‖ / 2 := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  exact rightVolterraValue_norm z

lemma rightVolterraOperator_sub_norm (k : ℤ) (x : ℂ) (z y : RightSpace k x) :
    ‖rightVolterraOperator k x z - rightVolterraOperator k x y‖ ≤ ‖z - y‖ / 2 := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro w
  change ‖rightVolterraValue k x z w - rightVolterraValue k x y w‖ ≤ _
  rw [rightVolterraValue_sub, norm_neg]
  exact rightGreenIntegral_half_bound (z - y) w

/-- Real Banach contraction on the actual complete BCF space of two-component vectors. -/
theorem rightVolterraOperator_contracting (k : ℤ) (x : ℂ) :
    ContractingWith (1 / 2 : ℝ≥0) (rightVolterraOperator k x) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro z y
  simpa [dist_eq_norm, div_eq_mul_inv, mul_comm] using rightVolterraOperator_sub_norm k x z y

def actualRightColumn (k : ℤ) (x : ℂ) : RightSpace k x :=
  ContractingWith.fixedPoint (rightVolterraOperator k x)
    (rightVolterraOperator_contracting k x)

lemma actualRightColumn_isFixedPt (k : ℤ) (x : ℂ) :
    rightVolterraOperator k x (actualRightColumn k x) = actualRightColumn k x :=
  (rightVolterraOperator_contracting k x).fixedPoint_isFixedPt

lemma actualRightColumn_norm (k : ℤ) (x : ℂ) : ‖actualRightColumn k x‖ ≤ 2 := by
  have h := rightVolterraOperator_norm k x (actualRightColumn k x)
  rw [actualRightColumn_isFixedPt] at h
  linarith

lemma actualRightColumn_equation (k : ℤ) (x : ℂ) (w : RightDomain k x) :
    actualRightColumn k x w = rayUnit -
      (∫ s : ℝ in Ioi 0, rightDamp s
        (pulledPhaseResidual k x (rightShift k x w s) *ᵥ
          actualRightColumn k x (rightShift k x w s))) := by
  have he := congrArg (fun z : RightSpace k x => z w) (actualRightColumn_isFixedPt k x)
  exact he.symm

lemma actualRightColumn_tail_bound (k : ℤ) (x : ℂ) (w : RightDomain k x) :
    ‖actualRightColumn k x w - rayUnit‖ ≤ 24 * phaseResidualBound k x *
      ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) := by
  rw [actualRightColumn_equation]
  have he (M : Vec2) : rayUnit - M - rayUnit = -M := by abel
  rw [he, norm_neg]
  apply (rightGreenIntegral_norm (actualRightColumn k x) w).trans
  have hC : 0 ≤ 12 * phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have h := mul_le_mul_of_nonneg_left (actualRightColumn_norm k x) hC
  convert! h using 1 <;> ring

def rightHolomorphicDomain (k : ℤ) (x : ℂ) : Set ℂ :=
  {w | verticalRadius k x < w.re}

lemma rightHolomorphicDomain_isOpen (k : ℤ) (x : ℂ) :
    IsOpen (rightHolomorphicDomain k x) :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Zero outside the actual domain, only to state ordinary complex differentiability on it. -/
def rightAmbient (k : ℤ) (x : ℂ) (z : RightSpace k x) (w : ℂ) : Vec2 :=
  if hw : verticalRadius k x < w.re then z ⟨w, hw⟩ else 0

@[simp] lemma rightAmbient_apply {k : ℤ} {x : ℂ} (z : RightSpace k x)
    (w : RightDomain k x) : rightAmbient k x z (w : ℂ) = z w := by
  simp only [rightAmbient, w.property, dite_true]

def rightAmbientGreenTerm (k : ℤ) (x : ℂ) (z : RightSpace k x)
    (w : ℂ) (s : ℝ) : Vec2 :=
  if hw : verticalRadius k x < w.re then rightGreenTerm k x z ⟨w, hw⟩ s else 0

@[simp] lemma rightAmbientGreenTerm_apply {k : ℤ} {x : ℂ} (z : RightSpace k x)
    (w : RightDomain k x) (s : ℝ) :
    rightAmbientGreenTerm k x z (w : ℂ) s = rightGreenTerm k x z w s := by
  simp only [rightAmbientGreenTerm, w.property, dite_true]

lemma differentiableOn_mat2_mulVec {U : Set ℂ} {f : ℂ → Mat2} {g : ℂ → Vec2}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fun w => f w *ᵥ g w) U := by
  apply differentiableOn_pi.mpr
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact DifferentiableOn.fun_sum fun j _ =>
    (differentiableOn_pi.mp (differentiableOn_pi.mp hf i) j).mul
      (differentiableOn_pi.mp hg j)

lemma differentiableOn_rightDamp {U : Set ℂ} {f : ℂ → Vec2} (s : ℝ)
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun w => rightDamp s (f w)) U := by
  apply differentiableOn_pi.mpr
  intro i
  fin_cases i
  · exact (differentiableOn_pi.mp hf 0).const_mul _
  · exact differentiableOn_pi.mp hf 1

lemma rightResidual_differentiableOn (k : ℤ) (x : ℂ) :
    DifferentiableOn ℂ (pulledPhaseResidual k x) (rightHolomorphicDomain k x) := by
  intro w hw
  let v : RightDomain k x := ⟨w, hw⟩
  have h := pulledPhaseResidual_analytic_slit
    (Or.inl (right_domain_re v)) (right_domain_size v)
  exact h.differentiableAt.differentiableWithinAt

lemma rightHolomorphicDomain_shift {k : ℤ} {x : ℂ} {w : ℂ}
    (hw : w ∈ rightHolomorphicDomain k x) {s : ℝ} (hs : 0 ≤ s) :
    w + (s : ℂ) ∈ rightHolomorphicDomain k x := by
  change verticalRadius k x < (w + (s : ℂ)).re
  simpa using lt_add_of_lt_of_nonneg hw hs

lemma rightAmbientGreenTerm_eq {k : ℤ} {x : ℂ} (z : RightSpace k x)
    {w : ℂ} (hw : w ∈ rightHolomorphicDomain k x) {s : ℝ} (hs : 0 ≤ s) :
    rightAmbientGreenTerm k x z w s = rightDamp s
      (pulledPhaseResidual k x (w + (s : ℂ)) *ᵥ
        rightAmbient k x z (w + (s : ℂ))) := by
  let v : RightDomain k x := ⟨w, hw⟩
  change rightAmbientGreenTerm k x z (v : ℂ) s = _
  rw [rightAmbientGreenTerm_apply, rightGreenTerm]
  rw [← rightAmbient_apply z (rightShift k x v s), rightShift_eq v hs]

lemma rightAmbientGreenTerm_differentiableOn {k : ℤ} {x : ℂ} (z : RightSpace k x)
    (hz : DifferentiableOn ℂ (rightAmbient k x z) (rightHolomorphicDomain k x))
    {s : ℝ} (hs : 0 ≤ s) :
    DifferentiableOn ℂ (fun w => rightAmbientGreenTerm k x z w s)
      (rightHolomorphicDomain k x) := by
  have hshift : DifferentiableOn ℂ (fun w : ℂ => w + (s : ℂ))
      (rightHolomorphicDomain k x) := differentiableOn_id.add_const _
  have hmaps : MapsTo (fun w : ℂ => w + (s : ℂ))
      (rightHolomorphicDomain k x) (rightHolomorphicDomain k x) :=
    fun _ hw => rightHolomorphicDomain_shift hw hs
  have hR := (rightResidual_differentiableOn k x).comp hshift hmaps
  have hZ := hz.comp hshift hmaps
  have hp := differentiableOn_rightDamp s (differentiableOn_mat2_mulVec hR hZ)
  apply hp.congr
  intro w hw
  exact rightAmbientGreenTerm_eq z hw hs

lemma rightAmbientGreenTerm_aestronglyMeasurable (k : ℤ) (x : ℂ)
    (z : RightSpace k x) (w : ℂ) :
    AEStronglyMeasurable (rightAmbientGreenTerm k x z w) (volume.restrict (Ioi 0)) := by
  unfold rightAmbientGreenTerm
  split_ifs with hw
  · exact ((rightGreenTerm_continuous k x z).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact aestronglyMeasurable_const

/-- The true operator preserves holomorphy by its own global integrable bound. -/
theorem rightVolterraOperator_holomorphic {k : ℤ} {x : ℂ} (z : RightSpace k x)
    (hz : DifferentiableOn ℂ (rightAmbient k x z) (rightHolomorphicDomain k x)) :
    DifferentiableOn ℂ (rightAmbient k x (rightVolterraOperator k x z))
      (rightHolomorphicDomain k x) := by
  have hhol : ∀ᵐ s : ℝ ∂(volume.restrict (Ioi 0)),
      DifferentiableOn ℂ (fun w => rightAmbientGreenTerm k x z w s)
        (rightHolomorphicDomain k x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact rightAmbientGreenTerm_differentiableOn z hz hs.le
  have hbound : ∀ᵐ s : ℝ ∂(volume.restrict (Ioi 0)),
      ∀ w ∈ rightHolomorphicDomain k x, ‖rightAmbientGreenTerm k x z w s‖ ≤
        (2 * phaseResidualBound k x * ‖z‖) * (s + verticalRadius k x) ^ (-6 / 5 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs w hw
    change verticalRadius k x < w.re at hw
    simpa only [rightAmbientGreenTerm, hw, dite_true] using
      rightGreenTerm_uniform_bound z (⟨w, hw⟩ : RightDomain k x) hs.le
  have hint : IntegrableOn (fun s : ℝ => (2 * phaseResidualBound k x * ‖z‖) *
      (s + verticalRadius k x) ^ (-6 / 5 : ℝ)) (Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (a := (-6 / 5 : ℝ))
      (m := verticalRadius k x) (by norm_num)
      (by linarith [(verticalRadius_bounds k x).1] : -verticalRadius k x < 0)).const_mul _
  have hIntegral := differentiableOn_integral_of_holomorphic_dominated
    (rightHolomorphicDomain_isOpen k x)
    (rightAmbientGreenTerm_aestronglyMeasurable k x z) hhol hbound hint
  have hc : DifferentiableOn ℂ (fun _ : ℂ => (rayUnit : Vec2))
      (rightHolomorphicDomain k x) := differentiableOn_const _
  apply (hc.sub hIntegral).congr
  intro w hw
  change verticalRadius k x < w.re at hw
  simp only [rightAmbient, hw, dite_true]
  change rightVolterraValue k x z ⟨w, hw⟩ = _
  simp only [rightVolterraValue, rightGreenIntegral]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _hs
  exact (rightAmbientGreenTerm_apply z ⟨w, hw⟩ s).symm

def actualRightIterate (k : ℤ) (x : ℂ) (n : ℕ) : RightSpace k x :=
  (rightVolterraOperator k x)^[n] (BoundedContinuousFunction.const _ (rayUnit : Vec2))

lemma actualRightIterate_holomorphic (k : ℤ) (x : ℂ) (n : ℕ) :
    DifferentiableOn ℂ (rightAmbient k x (actualRightIterate k x n))
      (rightHolomorphicDomain k x) := by
  induction n with
  | zero =>
    apply (differentiableOn_const (c := (rayUnit : Vec2))).congr
    intro w hw
    change verticalRadius k x < w.re at hw
    simp only [actualRightIterate, Function.iterate_zero, id_eq,
      rightAmbient, hw, dite_true, BoundedContinuousFunction.const_apply]
  | succ n ih =>
    simpa only [actualRightIterate, Function.iterate_succ_apply'] using
      rightVolterraOperator_holomorphic (actualRightIterate k x n) ih

lemma actualRightIterate_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (actualRightIterate k x) atTop (𝓝 (actualRightColumn k x)) :=
  (rightVolterraOperator_contracting k x).tendsto_iterate_fixedPoint _

lemma actualRightIterate_tendstoUniformlyOn (k : ℤ) (x : ℂ) :
    TendstoUniformlyOn (fun n => rightAmbient k x (actualRightIterate k x n))
      (rightAmbient k x (actualRightColumn k x)) atTop
      (rightHolomorphicDomain k x) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (actualRightIterate_tendsto k x) ε hε]
    with n hn w hw
  let v : RightDomain k x := ⟨w, hw⟩
  change dist (rightAmbient k x (actualRightColumn k x) (v : ℂ))
    (rightAmbient k x (actualRightIterate k x n) (v : ℂ)) < ε
  rw [rightAmbient_apply, rightAmbient_apply, dist_comm]
  exact (BoundedContinuousFunction.dist_coe_le_dist v).trans_lt hn

/-- The actual right-domain Banach fixed point is holomorphic on its whole domain. -/
theorem actualRightColumn_holomorphic (k : ℤ) (x : ℂ) :
    DifferentiableOn ℂ (rightAmbient k x (actualRightColumn k x))
      (rightHolomorphicDomain k x) :=
  (actualRightIterate_tendstoUniformlyOn k x).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (actualRightIterate_holomorphic k x))
    (rightHolomorphicDomain_isOpen k x)


theorem actualRightColumn_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (fun w : RightDomain k x => actualRightColumn k x w)
      (comap (fun w : RightDomain k x => ‖(w : ℂ)‖) atTop) (𝓝 rayUnit) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun w : RightDomain k x => ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ))
      (comap (fun w : RightDomain k x => ‖(w : ℂ)‖) atTop) (𝓝 0) := by
    have hn : Tendsto (fun w : RightDomain k x => ‖(w : ℂ)‖)
        (comap (fun w : RightDomain k x => ‖(w : ℂ)‖) atTop) atTop := tendsto_comap
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hn
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (by simpa only [mul_zero] using ht.const_mul (24 * phaseResidualBound k x))
  exact Eventually.of_forall (actualRightColumn_tail_bound k x)

def rightDampCLM (t : ℝ) : Vec2 →L[ℂ] Vec2 where
  toFun := rightDamp t
  map_add' v z := by ext i; fin_cases i <;> simp [rightDamp, mul_add]
  map_smul' c v := by ext i; fin_cases i <;> simp [rightDamp]; ring
  cont := by
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop [rightDamp]

lemma rightDamp_unit (t : ℝ) : rightDamp t rayUnit = rayUnit := by
  ext i
  fin_cases i <;> simp [rightDamp, rayUnit]

lemma rightDamp_zero (v : Vec2) : rightDamp 0 v = v := by
  ext i
  fin_cases i <;> simp [rightDamp]

lemma rightDamp_add (t s : ℝ) (v : Vec2) :
    rightDamp t (rightDamp s v) = rightDamp (t + s) v := by
  ext i
  fin_cases i <;> simp [rightDamp, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]

lemma rightShift_add {k : ℤ} {x : ℂ} (w : RightDomain k x) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    rightShift k x (rightShift k x w t) s = rightShift k x w (t + s) := by
  apply Subtype.ext
  rw [rightShift_eq _ hs, rightShift_eq _ ht, rightShift_eq _ (add_nonneg ht hs)]
  push_cast
  ring

lemma rightGreenIntegral_shift {k : ℤ} {x : ℂ} (z : RightSpace k x)
    (w : RightDomain k x) {t : ℝ} (ht : 0 ≤ t) :
    rightDamp t (rightGreenIntegral k x z (rightShift k x w t)) =
      ∫ s : ℝ in Ioi t, rightGreenTerm k x z w s := by
  have hL := (rightDampCLM t).integral_comp_comm
    (rightGreenTerm_integrable z (rightShift k x w t))
  change (∫ s : ℝ in Ioi 0,
    rightDamp t (rightGreenTerm k x z (rightShift k x w t) s)) =
      rightDamp t (rightGreenIntegral k x z (rightShift k x w t)) at hL
  rw [← hL, ← integral_Ioi_translate (rightGreenTerm k x z w) t]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  simp only [rightGreenTerm, rightShift_add w ht hs.le, rightDamp_add]

lemma actualRightColumn_translated_tail (k : ℤ) (x : ℂ) (w : RightDomain k x)
    {t : ℝ} (ht : 0 ≤ t) :
    rightDamp t (actualRightColumn k x (rightShift k x w t)) =
      rayUnit - (∫ s : ℝ in Ioi t, rightGreenTerm k x (actualRightColumn k x) w s) := by
  have hfixed := actualRightColumn_equation k x (rightShift k x w t)
  change actualRightColumn k x (rightShift k x w t) =
    rayUnit - rightGreenIntegral k x (actualRightColumn k x) (rightShift k x w t) at hfixed
  rw [hfixed]
  change rightDampCLM t (rayUnit - rightGreenIntegral k x
    (actualRightColumn k x) (rightShift k x w t)) = _
  rw [map_sub]
  change rightDamp t rayUnit - rightDamp t
    (rightGreenIntegral k x (actualRightColumn k x) (rightShift k x w t)) = _
  rw [rightDamp_unit, rightGreenIntegral_shift _ _ ht]

lemma actualRightColumn_translated_integral (k : ℤ) (x : ℂ) (w : RightDomain k x)
    {t : ℝ} (ht : 0 ≤ t) :
    rightDamp t (rightAmbient k x (actualRightColumn k x) ((w : ℂ) + (t : ℂ))) =
      actualRightColumn k x w +
        (∫ s : ℝ in 0..t, rightGreenTerm k x (actualRightColumn k x) w s) := by
  rw [← rightShift_eq w ht, rightAmbient_apply, actualRightColumn_translated_tail k x w ht]
  have hfixed := actualRightColumn_equation k x w
  change actualRightColumn k x w =
    rayUnit - (∫ s : ℝ in Ioi 0, rightGreenTerm k x (actualRightColumn k x) w s) at hfixed
  rw [hfixed, ← intervalIntegral.integral_Ioi_sub_Ioi
    (rightGreenTerm_integrable (actualRightColumn k x) w) ht]
  abel

def rightGrowth (v : Vec2) : Vec2 := ![2 * v 0, 0]

lemma actualRightColumn_damped_hasDerivAt (k : ℤ) (x : ℂ) (w : RightDomain k x) :
    HasDerivAt (fun t : ℝ => rightDamp t
      (rightAmbient k x (actualRightColumn k x) ((w : ℂ) + (t : ℂ))))
      (deriv (rightAmbient k x (actualRightColumn k x)) (w : ℂ) -
        rightGrowth (actualRightColumn k x w)) 0 := by
  have hH := (actualRightColumn_holomorphic k x).differentiableAt
    ((rightHolomorphicDomain_isOpen k x).mem_nhds w.property)
  have hline : HasDerivAt (fun t : ℝ => (w : ℂ) + (t : ℂ)) 1 0 := by
    exact Complex.ofRealCLM.hasDerivAt.const_add (w : ℂ)
  have hcomp := hH.hasDerivAt.scomp_of_eq 0 hline (by simp)
  have he : HasDerivAt (fun t : ℝ => Complex.exp (-2 * (t : ℂ))) (-2) 0 := by
    convert! (Complex.ofRealCLM.hasDerivAt.const_mul (-2 : ℂ)).cexp using 1; simp
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert! he.mul (hasDerivAt_pi.mp hcomp 0) using 1
    simp only [Function.comp_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, add_zero,
      rightAmbient_apply, one_smul, one_mul, Pi.sub_apply]
    change deriv (rightAmbient k x (actualRightColumn k x)) (w : ℂ) 0 -
      2 * actualRightColumn k x w 0 = _
    ring
  · convert! hasDerivAt_pi.mp hcomp 1 using 1
    simp [rightGrowth]

lemma actualRightColumn_horizontal_FTC (k : ℤ) (x : ℂ) (w : RightDomain k x) :
    HasDerivWithinAt (fun t : ℝ => rightDamp t
      (rightAmbient k x (actualRightColumn k x) ((w : ℂ) + (t : ℂ))))
      (pulledPhaseResidual k x w *ᵥ actualRightColumn k x w) (Ici 0) 0 := by
  have hc : Continuous (rightGreenTerm k x (actualRightColumn k x) w) := by
    have hp : Continuous (fun s : ℝ => (w, s)) := continuous_const.prodMk continuous_id
    convert! (rightGreenTerm_continuous k x (actualRightColumn k x)).comp hp using 1
  have hd : HasDerivAt (fun t : ℝ =>
      ∫ s : ℝ in 0..t, rightGreenTerm k x (actualRightColumn k x) w s)
      (rightGreenTerm k x (actualRightColumn k x) w 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hsum := hd.const_add (actualRightColumn k x w)
  have hsource : rightGreenTerm k x (actualRightColumn k x) w 0 =
      pulledPhaseResidual k x w *ᵥ actualRightColumn k x w := by
    simp only [rightGreenTerm, rightShift, max_self, Complex.ofReal_zero, add_zero,
      rightDamp_zero]
  rw [hsource] at hsum
  apply hsum.hasDerivWithinAt.congr
  · intro t ht
    exact actualRightColumn_translated_integral k x w ht
  · exact actualRightColumn_translated_integral k x w (le_refl 0)

/-- Actual complex differential equation; no derivative or regularity field is supplied. -/
theorem actualRightColumn_hasDerivAt (k : ℤ) (x : ℂ) (w : RightDomain k x) :
    HasDerivAt (rightAmbient k x (actualRightColumn k x))
      (rightGrowth (actualRightColumn k x w) +
        pulledPhaseResidual k x w *ᵥ actualRightColumn k x w) (w : ℂ) := by
  have hH := (actualRightColumn_holomorphic k x).differentiableAt
    ((rightHolomorphicDomain_isOpen k x).mem_nhds w.property)
  have heq := (uniqueDiffWithinAt_Ici 0).eq_deriv (Ici 0)
    (actualRightColumn_damped_hasDerivAt k x w).hasDerivWithinAt
    (actualRightColumn_horizontal_FTC k x w)
  apply hH.hasDerivAt.congr_deriv
  simpa only [add_comm] using eq_add_of_sub_eq heq

end WP.Analysis.PainleveCommonColumnActual
