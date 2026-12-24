import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualVerticalMatrixHolomorphic
import Mathlib.MeasureTheory.Group.Integral

/-! Genuine vertical tail translation and FTC for the SAME holomorphic matrix fixed point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma verticalConjugate_one (t : ℝ) : verticalConjugate t 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [verticalConjugate, verticalLeft, verticalRight, Matrix.mul_apply,
      Fin.sum_univ_two, neg_mul, Complex.exp_neg]

lemma verticalConjugate_add (t s : ℝ) (M : Mat2) :
    verticalConjugate t (verticalConjugate s M) = verticalConjugate (t + s) M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [verticalConjugate, verticalLeft, verticalRight, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct, Complex.ofReal_add,
      add_mul, Complex.exp_add] <;> ring

def verticalConjugateCLM (t : ℝ) : Mat2 →L[ℂ] Mat2 where
  toFun := verticalConjugate t
  map_add' M N := by simp only [verticalConjugate, mul_add, add_mul]
  map_smul' c M := by
    simp only [verticalConjugate, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
  cont := by
    unfold verticalConjugate
    exact (continuous_const.mul continuous_id).mul continuous_const

lemma verticalShift_add {k : ℤ} {x : ℂ} (w : VerticalDomain k x) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    verticalShift k x (verticalShift k x w t) s = verticalShift k x w (t + s) := by
  apply Subtype.ext
  rw [verticalShift_eq _ hs, verticalShift_eq _ ht, verticalShift_eq _ (add_nonneg ht hs)]
  push_cast
  ring

lemma verticalGreenTerm_shift {k : ℤ} {x : ℂ} (z : VerticalSpace k x)
    (w : VerticalDomain k x) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    verticalConjugate t (verticalGreenTerm k x z (verticalShift k x w t) s) =
      verticalGreenTerm k x z w (t + s) := by
  simp only [verticalGreenTerm, verticalShift_add w ht hs, verticalConjugate_add]

lemma integral_Ioi_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ) :
    (∫ s : ℝ in Ioi 0, f (t + s)) = ∫ s : ℝ in Ioi t, f s := by
  have hpre : (fun s : ℝ => t + s) ⁻¹' Ioi t = Ioi 0 := by
    ext s
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [← hpre]
  exact (measurePreserving_add_left volume t).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft t).measurableEmbedding f (Ioi t)

lemma verticalGreenIntegral_shift {k : ℤ} {x : ℂ} (z : VerticalSpace k x)
    (w : VerticalDomain k x) {t : ℝ} (ht : 0 ≤ t) :
    verticalConjugate t (verticalGreenIntegral k x z (verticalShift k x w t)) =
      ∫ s : ℝ in Ioi t, verticalGreenTerm k x z w s := by
  have hL := (verticalConjugateCLM t).integral_comp_comm
    (verticalGreenTerm_integrable z (verticalShift k x w t))
  change (∫ s : ℝ in Ioi 0,
    verticalConjugate t (verticalGreenTerm k x z (verticalShift k x w t) s)) =
      verticalConjugate t (verticalGreenIntegral k x z (verticalShift k x w t)) at hL
  rw [← hL, ← integral_Ioi_translate (verticalGreenTerm k x z w) t]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  exact verticalGreenTerm_shift z w ht hs.le

/-- Exact tail identity on the real vertical translation semigroup, before differentiating. -/
lemma actualVerticalMatrix_translated_tail (k : ℤ) (x : ℂ) (w : VerticalDomain k x)
    {t : ℝ} (ht : 0 ≤ t) :
    verticalConjugate t (actualVerticalMatrix k x (verticalShift k x w t)) =
      1 - I • (∫ s : ℝ in Ioi t,
        verticalGreenTerm k x (actualVerticalMatrix k x) w s) := by
  have hfixed := actualVerticalMatrix_equation k x (verticalShift k x w t)
  change actualVerticalMatrix k x (verticalShift k x w t) =
    1 - I • verticalGreenIntegral k x (actualVerticalMatrix k x)
      (verticalShift k x w t) at hfixed
  rw [hfixed]
  change verticalConjugateCLM t (1 - I • verticalGreenIntegral k x
    (actualVerticalMatrix k x) (verticalShift k x w t)) = _
  rw [map_sub, map_smul]
  change verticalConjugate t 1 - I • verticalConjugate t
    (verticalGreenIntegral k x (actualVerticalMatrix k x) (verticalShift k x w t)) = _
  rw [verticalConjugate_one, verticalGreenIntegral_shift _ _ ht]

lemma actualVerticalMatrix_translated_integral (k : ℤ) (x : ℂ) (w : VerticalDomain k x)
    {t : ℝ} (ht : 0 ≤ t) :
    verticalConjugate t (verticalAmbient k x (actualVerticalMatrix k x)
      ((w : ℂ) + (t : ℂ) * I)) = actualVerticalMatrix k x w + I •
        (∫ s : ℝ in 0..t, verticalGreenTerm k x (actualVerticalMatrix k x) w s) := by
  rw [← verticalShift_eq w ht, verticalAmbient_apply,
    actualVerticalMatrix_translated_tail k x w ht]
  have hfixed := actualVerticalMatrix_equation k x w
  change actualVerticalMatrix k x w =
    1 - I • (∫ s : ℝ in Ioi 0,
      verticalGreenTerm k x (actualVerticalMatrix k x) w s) at hfixed
  rw [hfixed, ← intervalIntegral.integral_Ioi_sub_Ioi
    (verticalGreenTerm_integrable (actualVerticalMatrix k x) w) ht]
  module

lemma mat2_hasDerivAt_mul_real {F G : ℝ → Mat2} {F' G' : Mat2} {t : ℝ}
    (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun s => F s * G s) (F' * G t + F t * G') t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hf a b := hasDerivAt_pi.mp (hasDerivAt_pi.mp hF a) b
  have hg a b := hasDerivAt_pi.mp (hasDerivAt_pi.mp hG a) b
  convert! ((hf i 0).mul (hg 0 j)).add ((hf i 1).mul (hg 1 j)) using 1
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.mul_def, Pi.add_def]
  · simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two]
    ring

lemma verticalLeft_zero : verticalLeft 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
  simp [verticalLeft]

lemma verticalRight_zero : verticalRight 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
  simp [verticalRight]

lemma verticalLeft_hasDerivAt_zero : HasDerivAt verticalLeft ((-I) • sigma3) 0 := by
  have hm : HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ) * I)) (-I) 0 := by
    convert! (Complex.ofRealCLM.hasDerivAt.neg.mul_const I).cexp using 1; simp
  have hp : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * I)) I 0 := by
    convert! (Complex.ofRealCLM.hasDerivAt.mul_const I).cexp using 1; simp
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [verticalLeft, sigma3] using hm
  · simpa [verticalLeft, sigma3] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · simpa [verticalLeft, sigma3] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · simpa [verticalLeft, sigma3] using hp

lemma verticalRight_hasDerivAt_zero : HasDerivAt verticalRight (I • sigma3) 0 := by
  have hm : HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ) * I)) (-I) 0 := by
    convert! (Complex.ofRealCLM.hasDerivAt.neg.mul_const I).cexp using 1; simp
  have hp : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * I)) I 0 := by
    convert! (Complex.ofRealCLM.hasDerivAt.mul_const I).cexp using 1; simp
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [verticalRight, sigma3] using hp
  · simpa [verticalRight, sigma3] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · simpa [verticalRight, sigma3] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · simpa [verticalRight, sigma3] using hm

lemma actualVerticalMatrix_conjugate_hasDerivAt (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    HasDerivAt (fun t : ℝ => verticalConjugate t
      (verticalAmbient k x (actualVerticalMatrix k x) ((w : ℂ) + (t : ℂ) * I)))
      (I • (deriv (verticalAmbient k x (actualVerticalMatrix k x)) (w : ℂ) -
        sigma3 * actualVerticalMatrix k x w + actualVerticalMatrix k x w * sigma3)) 0 := by
  have hW := (actualVerticalMatrix_holomorphic k x).differentiableAt
    ((verticalHolomorphicDomain_isOpen k x).mem_nhds w.property)
  have hline : HasDerivAt (fun t : ℝ => (w : ℂ) + (t : ℂ) * I) I 0 := by
    convert! (Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (w : ℂ) using 1; simp
  have hcomp := hW.hasDerivAt.scomp_of_eq 0 hline (by simp)
  have hprod := mat2_hasDerivAt_mul_real
    (mat2_hasDerivAt_mul_real verticalLeft_hasDerivAt_zero hcomp)
    verticalRight_hasDerivAt_zero
  convert! hprod using 1
  simp only [verticalLeft_zero, verticalRight_zero, Function.comp_def,
    Complex.ofReal_zero, zero_mul, add_zero, verticalAmbient_apply,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  module

/-- The actual endpoint FTC is obtained from the translated integral identity on t >= 0. -/
lemma actualVerticalMatrix_vertical_FTC (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    HasDerivWithinAt (fun t : ℝ => verticalConjugate t
      (verticalAmbient k x (actualVerticalMatrix k x) ((w : ℂ) + (t : ℂ) * I)))
      (I • (pulledPhaseResidual k x w * actualVerticalMatrix k x w)) (Ici 0) 0 := by
  have hc : Continuous (verticalGreenTerm k x (actualVerticalMatrix k x) w) := by
    have hp : Continuous (fun s : ℝ => (w, s)) := continuous_const.prodMk continuous_id
    convert! (verticalGreenTerm_continuous k x (actualVerticalMatrix k x)).comp hp using 1
  have hd : HasDerivAt (fun t : ℝ =>
      ∫ s : ℝ in 0..t, verticalGreenTerm k x (actualVerticalMatrix k x) w s)
      (verticalGreenTerm k x (actualVerticalMatrix k x) w 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hsum : HasDerivAt (fun t : ℝ => actualVerticalMatrix k x w + I •
      (∫ s : ℝ in 0..t, verticalGreenTerm k x (actualVerticalMatrix k x) w s))
      (I • verticalGreenTerm k x (actualVerticalMatrix k x) w 0) 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (actualVerticalMatrix k x w)).add
      (hd.fun_const_smul I) using 1
    simp only [zero_add]
  have hsource : verticalGreenTerm k x (actualVerticalMatrix k x) w 0 =
      pulledPhaseResidual k x w * actualVerticalMatrix k x w := by
    simp [verticalGreenTerm, verticalConjugate, verticalShift, verticalLeft_zero,
      verticalRight_zero]
  rw [hsource] at hsum
  apply hsum.hasDerivWithinAt.congr
  · intro t ht
    exact actualVerticalMatrix_translated_integral k x w ht
  · exact actualVerticalMatrix_translated_integral k x w (le_refl 0)

/-- FULL matrix phase equation, including BOTH terms of the commutator. -/
theorem actualVerticalMatrix_hasDerivAt (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    HasDerivAt (verticalAmbient k x (actualVerticalMatrix k x))
      (sigma3 * actualVerticalMatrix k x w - actualVerticalMatrix k x w * sigma3 +
        pulledPhaseResidual k x w * actualVerticalMatrix k x w) (w : ℂ) := by
  have hW := (actualVerticalMatrix_holomorphic k x).differentiableAt
    ((verticalHolomorphicDomain_isOpen k x).mem_nhds w.property)
  have heq := (uniqueDiffWithinAt_Ici 0).eq_deriv (Ici 0)
    (actualVerticalMatrix_conjugate_hasDerivAt k x w).hasDerivWithinAt
    (actualVerticalMatrix_vertical_FTC k x w)
  have hcancel := congrArg (fun M : Mat2 => (I⁻¹ : ℂ) • M) heq
  simp only [inv_smul_smul₀ Complex.I_ne_zero] at hcancel
  apply hW.hasDerivAt.congr_deriv
  calc
    _ = (deriv (verticalAmbient k x (actualVerticalMatrix k x)) (w : ℂ) -
        sigma3 * actualVerticalMatrix k x w + actualVerticalMatrix k x w * sigma3) +
        sigma3 * actualVerticalMatrix k x w - actualVerticalMatrix k x w * sigma3 := by abel
    _ = _ := by rw [hcancel]; abel

/-- Normal actual parameters only: ONE original full matrix supplies its Volterra equation,
holomorphy, complete commutator ODE, infinity normalization and two-sided inverse together. -/
theorem exists_actual_vertical_matrix_holomorphic_ode (k : ℤ) {x : ℂ}
    (_hx : x ∈ actualKapaevRegularSet k) :
    ∃ W : VerticalSpace k x, ‖W‖ ≤ 2 ∧
      DifferentiableOn ℂ (verticalAmbient k x W) (verticalHolomorphicDomain k x) ∧
      (∀ w : VerticalDomain k x, HasDerivAt (verticalAmbient k x W)
        (sigma3 * W w - W w * sigma3 + pulledPhaseResidual k x w * W w) (w : ℂ)) ∧
      (∀ w : VerticalDomain k x, W w = 1 - I •
        (∫ s : ℝ in Ioi 0, verticalLeft s *
          (pulledPhaseResidual k x (verticalShift k x w s) * W (verticalShift k x w s)) *
            verticalRight s)) ∧
      (∀ w : VerticalDomain k x, ‖W w - 1‖ ≤ 24 * phaseResidualBound k x *
        ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) ∧ ‖W w - 1‖ ≤ 1 / 8) ∧
      (∃ V : VerticalDomain k x → Mat2, ∀ w, V w * W w = 1 ∧ W w * V w = 1) ∧
      Tendsto (fun w : VerticalDomain k x => W w)
        (comap (fun w : VerticalDomain k x => ‖(w : ℂ)‖) atTop) (𝓝 (1 : Mat2)) := by
  exact ⟨actualVerticalMatrix k x, actualVerticalMatrix_norm k x,
    actualVerticalMatrix_holomorphic k x, actualVerticalMatrix_hasDerivAt k x,
    actualVerticalMatrix_equation k x,
    fun w => ⟨actualVerticalMatrix_tail_bound k x w, actualVerticalMatrix_near_one k x w⟩,
    ⟨actualVerticalMatrixInverse k x, actualVerticalMatrix_inverse k x⟩,
    actualVerticalMatrix_tendsto k x⟩

end WP.Analysis.PainleveVerticalActual
