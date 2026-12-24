import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualPhaseInverseSlitExtension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-! A true full-matrix vertical Green kernel, with exact diagonal isometries and real tails. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual
open scoped Topology NNReal Matrix.Norms.Elementwise

def verticalLeft (s : ℝ) : Mat2 :=
  !![Complex.exp (-(s : ℂ) * I), 0; 0, Complex.exp ((s : ℂ) * I)]

def verticalRight (s : ℝ) : Mat2 :=
  !![Complex.exp ((s : ℂ) * I), 0; 0, Complex.exp (-(s : ℂ) * I)]

def verticalConjugate (s : ℝ) (M : Mat2) : Mat2 := verticalLeft s * M * verticalRight s

lemma verticalConjugate_entry_norm (s : ℝ) (M : Mat2) (i j : Fin 2) :
    ‖verticalConjugate s M i j‖ = ‖M i j‖ := by
  fin_cases i <;> fin_cases j <;>
    simp [verticalConjugate, verticalLeft, verticalRight, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct, Complex.norm_exp, Complex.mul_re]

/-- BOTH diagonal actions are kept. No coarse matrix-product norm factor is used here. -/
lemma verticalConjugate_norm (s : ℝ) (M : Mat2) : ‖verticalConjugate s M‖ = ‖M‖ := by
  apply le_antisymm
  · apply (Matrix.norm_le_iff (norm_nonneg M)).mpr
    intro i j
    rw [verticalConjugate_entry_norm]
    exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm M _)
  · apply (Matrix.norm_le_iff (norm_nonneg (verticalConjugate s M))).mpr
    intro i j
    rw [← verticalConjugate_entry_norm s M i j]
    exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm (verticalConjugate s M) _)

lemma verticalConjugate_sub (s : ℝ) (M N : Mat2) :
    verticalConjugate s (M - N) = verticalConjugate s M - verticalConjugate s N := by
  simp only [verticalConjugate, mul_sub, sub_mul]

lemma vertical_norm_lower {w : ℂ} {s : ℝ} (hw : 0 ≤ w.im) (hs : 0 ≤ s) :
    ‖w‖ ≤ ‖w + (s : ℂ) * I‖ ∧ s ≤ ‖w + (s : ℂ) * I‖ ∧
      w.im + s ≤ ‖w + (s : ℂ) * I‖ := by
  have he : ‖w + (s : ℂ) * I‖ ^ 2 = ‖w‖ ^ 2 + 2 * w.im * s + s ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hi : w.im + s ≤ ‖w + (s : ℂ) * I‖ := by
    have hh := (le_abs_self (w + (s : ℂ) * I).im).trans (abs_im_le_norm _)
    simpa using hh
  exact ⟨by nlinarith [norm_nonneg w, norm_nonneg (w + (s : ℂ) * I), mul_nonneg hw hs],
    by linarith, hi⟩

lemma vertical_power_continuousOn {w : ℂ} (hw : 0 < w.im) :
    ContinuousOn (fun s : ℝ => ‖w + (s : ℂ) * I‖ ^ (-6 / 5 : ℝ)) (Ici 0) := by
  intro s hs
  have hn : 0 < ‖w + (s : ℂ) * I‖ :=
    lt_of_lt_of_le (by linarith [show 0 ≤ s from hs] : 0 < w.im + s)
      (vertical_norm_lower hw.le hs).2.2
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.rpow_const
  · fun_prop
  · exact Or.inl hn.ne'

lemma vertical_power_integrable {w : ℂ} (hw : 0 < w.im) :
    IntegrableOn (fun s : ℝ => ‖w + (s : ℂ) * I‖ ^ (-6 / 5 : ℝ)) (Ioi 0) := by
  apply (integrableOn_add_rpow_Ioi_of_lt (a := (-6 / 5 : ℝ)) (m := w.im)
    (by norm_num) (by linarith : -w.im < 0)).mono'
  · exact ((vertical_power_continuousOn hw).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [show 0 < s from hs] : 0 < s + w.im)
      (by simpa only [add_comm] using (vertical_norm_lower hw.le hs.le).2.2) (by norm_num)

/-- The genuine scalar vertical tail budget, split at s=normw. -/
lemma vertical_power_integral {w : ℂ} (hw : 0 < w.im) :
    (∫ s : ℝ in Ioi 0, ‖w + (s : ℂ) * I‖ ^ (-6 / 5 : ℝ)) ≤
      6 * ‖w‖ ^ (-1 / 5 : ℝ) := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (by intro h; simp [h] at hw)
  have hf := vertical_power_integrable hw
  have hfA := hf.mono_set (Ioi_subset_Ioi hw0.le)
  have hp := integrableOn_Ioi_rpow_of_lt (a := (-6 / 5 : ℝ)) (by norm_num) hw0
  have hTail : (∫ s : ℝ in Ioi ‖w‖, ‖w + (s : ℂ) * I‖ ^ (-6 / 5 : ℝ)) ≤
      5 * ‖w‖ ^ (-1 / 5 : ℝ) := by
    calc
      _ ≤ ∫ s : ℝ in Ioi ‖w‖, s ^ (-6 / 5 : ℝ) := by
        apply setIntegral_mono_on hfA hp measurableSet_Ioi
        intro s hs
        exact Real.rpow_le_rpow_of_nonpos (hw0.trans hs)
          (vertical_norm_lower hw.le (hw0.le.trans hs.le)).2.1 (by norm_num)
      _ = _ := by rw [integral_Ioi_rpow_of_lt (by norm_num) hw0]; norm_num; ring
  have hi : IntervalIntegrable (fun s : ℝ => ‖w + (s : ℂ) * I‖ ^ (-6 / 5 : ℝ))
      volume 0 ‖w‖ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hw0.le).mpr (hf.mono_set Ioc_subset_Ioi_self)
  have hHead : (∫ s : ℝ in 0..‖w‖, ‖w + (s : ℂ) * I‖ ^ (-6 / 5 : ℝ)) ≤
      ‖w‖ ^ (-1 / 5 : ℝ) := by
    calc
      _ ≤ ∫ _s : ℝ in 0..‖w‖, ‖w‖ ^ (-6 / 5 : ℝ) := by
        apply intervalIntegral.integral_mono_on hw0.le hi intervalIntegrable_const
        intro s hs
        exact Real.rpow_le_rpow_of_nonpos hw0
          (vertical_norm_lower hw.le hs.1).1 (by norm_num)
      _ = _ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        nth_rw 1 [← Real.rpow_one ‖w‖]
        rw [← Real.rpow_add hw0]
        congr 1
        norm_num
  have hSplit := intervalIntegral.integral_Ioi_sub_Ioi hf hw0.le
  linarith

def verticalThreshold (k : ℤ) (x : ℂ) : ℝ :=
  phaseInverseRadius k x + 192 * phaseResidualBound k x + 2

def verticalRadius (k : ℤ) (x : ℂ) : ℝ := verticalThreshold k x ^ 5
abbrev VerticalDomain (k : ℤ) (x : ℂ) := {w : ℂ // verticalRadius k x < w.im}
abbrev VerticalSpace (k : ℤ) (x : ℂ) := BoundedContinuousFunction (VerticalDomain k x) Mat2

lemma phaseResidualBound_nonneg (k : ℤ) (x : ℂ) : 0 ≤ phaseResidualBound k x :=
  mul_nonneg (by norm_num) (infinityEBound_nonneg k x)

lemma verticalThreshold_bounds (k : ℤ) (x : ℂ) :
    1 < verticalThreshold k x ∧ phaseInverseRadius k x ≤ verticalThreshold k x ∧
      192 * phaseResidualBound k x ≤ verticalThreshold k x := by
  unfold verticalThreshold
  have hr := phaseInverseRadius_pos k x
  have hL := phaseResidualBound_nonneg k x
  constructor
  · linarith
  constructor <;> linarith

lemma verticalRadius_bounds (k : ℤ) (x : ℂ) :
    0 < verticalRadius k x ∧ phaseInverseRadius k x ≤ verticalRadius k x := by
  have hT := verticalThreshold_bounds k x
  exact ⟨pow_pos (zero_lt_one.trans hT.1) 5,
    hT.2.1.trans (le_self_pow₀ hT.1.le (by decide))⟩

lemma verticalRadius_budget (k : ℤ) (x : ℂ) :
    24 * phaseResidualBound k x * verticalRadius k x ^ (-1 / 5 : ℝ) ≤ 1 / 8 := by
  have hT := verticalThreshold_bounds k x
  have he : verticalRadius k x ^ (-1 / 5 : ℝ) = (verticalThreshold k x)⁻¹ := by
    rw [verticalRadius, ← Real.rpow_natCast_mul (zero_lt_one.trans hT.1).le]
    norm_num only [Nat.cast_ofNat]
    exact Real.rpow_neg_one _
  rw [he, ← div_eq_mul_inv]
  apply (div_le_iff₀ (zero_lt_one.trans hT.1)).mpr
  linarith [hT.2.2]

def verticalShift (k : ℤ) (x : ℂ) (w : VerticalDomain k x) (s : ℝ) : VerticalDomain k x :=
  ⟨w + (max 0 s : ℝ) * I, by
    simpa using lt_add_of_lt_of_nonneg w.property (le_max_left 0 s)⟩

lemma verticalShift_eq {k : ℤ} {x : ℂ} (w : VerticalDomain k x) {s : ℝ} (hs : 0 ≤ s) :
    (verticalShift k x w s : ℂ) = (w : ℂ) + (s : ℂ) * I := by
  simp only [verticalShift, max_eq_right hs]

lemma verticalShift_continuous (k : ℤ) (x : ℂ) :
    Continuous (fun p : VerticalDomain k x × ℝ => verticalShift k x p.1 p.2) := by
  apply Continuous.subtype_mk
  fun_prop [verticalShift]

lemma vertical_domain_im {k : ℤ} {x : ℂ} (w : VerticalDomain k x) : 0 < (w : ℂ).im :=
  (verticalRadius_bounds k x).1.trans w.property

lemma vertical_domain_size {k : ℤ} {x : ℂ} (w : VerticalDomain k x) :
    phaseInverseRadius k x < ‖(w : ℂ)‖ :=
  (verticalRadius_bounds k x).2.trans_lt
    (w.property.trans_le ((le_abs_self _).trans (abs_im_le_norm _)))

lemma verticalResidual_continuous (k : ℤ) (x : ℂ) :
    Continuous (fun w : VerticalDomain k x => pulledPhaseResidual k x w) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  have hs : (w : ℂ) ∈ slitPlane := Or.inr (vertical_domain_im w).ne'
  exact (pulledPhaseResidual_analytic_slit hs (vertical_domain_size w)).continuousAt.comp
    continuous_subtype_val.continuousAt

def verticalGreenTerm (k : ℤ) (x : ℂ) (z : VerticalSpace k x)
    (w : VerticalDomain k x) (s : ℝ) : Mat2 :=
  verticalConjugate s (pulledPhaseResidual k x (verticalShift k x w s) *
    z (verticalShift k x w s))

def verticalGreenIntegral (k : ℤ) (x : ℂ) (z : VerticalSpace k x)
    (w : VerticalDomain k x) : Mat2 := ∫ s : ℝ in Ioi 0, verticalGreenTerm k x z w s

def verticalVolterraValue (k : ℤ) (x : ℂ) (z : VerticalSpace k x)
    (w : VerticalDomain k x) : Mat2 := 1 - I • verticalGreenIntegral k x z w

lemma verticalGreenTerm_continuous (k : ℤ) (x : ℂ) (z : VerticalSpace k x) :
    Continuous (fun p : VerticalDomain k x × ℝ => verticalGreenTerm k x z p.1 p.2) := by
  have hS := verticalShift_continuous k x
  have hR := (verticalResidual_continuous k x).comp hS
  have hZ := z.continuous.comp hS
  have hL : Continuous verticalLeft := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> fun_prop [verticalLeft]
  have hE : Continuous verticalRight := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> fun_prop [verticalRight]
  exact ((hL.comp continuous_snd).mul (hR.mul hZ)).mul (hE.comp continuous_snd)

lemma verticalGreenTerm_norm {k : ℤ} {x : ℂ} (z : VerticalSpace k x)
    (w : VerticalDomain k x) {s : ℝ} (hs : 0 ≤ s) :
    ‖verticalGreenTerm k x z w s‖ ≤ 2 * phaseResidualBound k x * ‖z‖ *
      ‖(w : ℂ) + (s : ℂ) * I‖ ^ (-6 / 5 : ℝ) := by
  let v := verticalShift k x w s
  have hB := pulledPhaseResidual_bound_slit
    (Or.inr (vertical_domain_im v).ne') (vertical_domain_size v)
  rw [verticalGreenTerm, verticalConjugate_norm]
  calc
    _ ≤ 2 * ‖pulledPhaseResidual k x v‖ * ‖z v‖ := mat2_norm_mul_le _ _
    _ ≤ 2 * (phaseResidualBound k x * ‖(v : ℂ)‖ ^ (-6 / 5 : ℝ)) * ‖z‖ := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num))
        (z.norm_coe_le_norm v) (norm_nonneg _)
      exact mul_nonneg (by norm_num) (mul_nonneg (phaseResidualBound_nonneg k x)
        (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by rw [show (v : ℂ) = (w : ℂ) + (s : ℂ) * I from verticalShift_eq w hs]; ring

lemma verticalGreenTerm_integrable {k : ℤ} {x : ℂ} (z : VerticalSpace k x)
    (w : VerticalDomain k x) : IntegrableOn (verticalGreenTerm k x z w) (Ioi 0) := by
  apply ((vertical_power_integrable (vertical_domain_im w)).const_mul
    (2 * phaseResidualBound k x * ‖z‖)).mono'
  · exact ((verticalGreenTerm_continuous k x z).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact verticalGreenTerm_norm z w hs.le

lemma verticalGreenIntegral_norm {k : ℤ} {x : ℂ} (z : VerticalSpace k x)
    (w : VerticalDomain k x) : ‖verticalGreenIntegral k x z w‖ ≤
      12 * phaseResidualBound k x * ‖z‖ * ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) := by
  have hc : 0 ≤ 2 * phaseResidualBound k x * ‖z‖ := by
    exact mul_nonneg (mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x)) (norm_nonneg _)
  calc
    _ ≤ ∫ s : ℝ in Ioi 0, (2 * phaseResidualBound k x * ‖z‖) *
        ‖(w : ℂ) + (s : ℂ) * I‖ ^ (-6 / 5 : ℝ) := by
      apply norm_integral_le_of_norm_le
        ((vertical_power_integrable (vertical_domain_im w)).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact verticalGreenTerm_norm z w hs.le
    _ = (2 * phaseResidualBound k x * ‖z‖) *
        (∫ s : ℝ in Ioi 0, ‖(w : ℂ) + (s : ℂ) * I‖ ^ (-6 / 5 : ℝ)) := integral_const_mul _ _
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (vertical_power_integral (vertical_domain_im w)) hc
      convert! h using 1
      ring

lemma verticalGreenTerm_uniform_bound {k : ℤ} {x : ℂ} (z : VerticalSpace k x)
    (w : VerticalDomain k x) {s : ℝ} (hs : 0 ≤ s) :
    ‖verticalGreenTerm k x z w s‖ ≤ (2 * phaseResidualBound k x * ‖z‖) *
      (s + verticalRadius k x) ^ (-6 / 5 : ℝ) := by
  apply (verticalGreenTerm_norm z w hs).trans
  apply mul_le_mul_of_nonneg_left
  · apply Real.rpow_le_rpow_of_nonpos
    · linarith [(verticalRadius_bounds k x).1]
    · have h := (vertical_norm_lower (vertical_domain_im w).le hs).2.2
      linarith [w.property]
    · norm_num
  · exact mul_nonneg (mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x)) (norm_nonneg _)

/-- Actual parameter-integral continuity on the ENTIRE BCF domain. -/
lemma verticalVolterraValue_continuous (k : ℤ) (x : ℂ) (z : VerticalSpace k x) :
    Continuous (verticalVolterraValue k x z) := by
  have hJ := verticalGreenTerm_continuous k x z
  have hsC (w : VerticalDomain k x) : Continuous (fun s : ℝ => verticalGreenTerm k x z w s) := by
    have hp : Continuous (fun s : ℝ => (w, s)) := continuous_const.prodMk continuous_id
    convert! hJ.comp hp using 1
  have hwC (s : ℝ) : Continuous (fun w : VerticalDomain k x => verticalGreenTerm k x z w s) := by
    have hp : Continuous (fun w : VerticalDomain k x => (w, s)) :=
      continuous_id.prodMk continuous_const
    convert! hJ.comp hp using 1
  have hIntegral : Continuous (fun w : VerticalDomain k x =>
      ∫ s : ℝ, verticalGreenTerm k x z w s ∂(volume.restrict (Ioi 0))) := by
    apply continuous_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun (w : VerticalDomain k x) (s : ℝ) => verticalGreenTerm k x z w s)
      (bound := fun s => (2 * phaseResidualBound k x * ‖z‖) *
        (s + verticalRadius k x) ^ (-6 / 5 : ℝ))
    · exact fun w => (hsC w).aestronglyMeasurable
    · intro w
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact verticalGreenTerm_uniform_bound z w hs.le
    · exact (integrableOn_add_rpow_Ioi_of_lt (a := (-6 / 5 : ℝ))
        (m := verticalRadius k x) (by norm_num)
        (by linarith [(verticalRadius_bounds k x).1] : -verticalRadius k x < 0)).const_mul _
    · exact Eventually.of_forall hwC
  convert! (continuous_const : Continuous (fun _ : VerticalDomain k x => (1 : Mat2))).sub
    ((continuous_const : Continuous (fun _ : VerticalDomain k x => (I : ℂ))).smul hIntegral)
    using 1

lemma verticalGreenIntegral_sub (k : ℤ) (x : ℂ) (z y : VerticalSpace k x)
    (w : VerticalDomain k x) : verticalGreenIntegral k x (z - y) w =
      verticalGreenIntegral k x z w - verticalGreenIntegral k x y w := by
  have he : verticalGreenTerm k x (z - y) w = fun s =>
      verticalGreenTerm k x z w s - verticalGreenTerm k x y w s := by
    funext s
    simp only [verticalGreenTerm, BoundedContinuousFunction.sub_apply, mul_sub,
      verticalConjugate_sub]
  rw [verticalGreenIntegral, he, integral_sub (verticalGreenTerm_integrable z w)
    (verticalGreenTerm_integrable y w)]
  rfl

lemma verticalVolterraValue_sub (k : ℤ) (x : ℂ) (z y : VerticalSpace k x)
    (w : VerticalDomain k x) : verticalVolterraValue k x z w - verticalVolterraValue k x y w =
      -(I • verticalGreenIntegral k x (z - y) w) := by
  rw [verticalVolterraValue, verticalVolterraValue, verticalGreenIntegral_sub, smul_sub]
  abel

end WP.Analysis.PainleveVerticalActual
