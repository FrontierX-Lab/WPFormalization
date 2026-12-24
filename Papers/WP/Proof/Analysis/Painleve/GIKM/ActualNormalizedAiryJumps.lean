import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualNormalizedAiryFrames

/-! Concrete new F/R on the original four cones, with genuine full-side jumps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.ActualAiry
open Complex Set Filter Metric Matrix
open WP.Analysis.PainleveKapaevActual WP.Analysis.PainleveSpectralActual
open WP.Analysis.PainleveSpectralParameter
open scoped Topology Matrix.Norms.Elementwise ComplexConjugate

def normalizedAirySigma3 : Mat2 := !![1, 0; 0, -1]
def normalizedAirySigma1 : Mat2 := !![0, 1; 1, 0]

def normalizedAiryF (z : ℂ) : Mat2 :=
  if z.im < 0 then
    if Real.sqrt 3 * z.re - z.im < 0 then normalizedAiryExtension 0 z
    else normalizedAiryExtension 1 z
  else
    if 0 < Real.sqrt 3 * z.re + z.im then normalizedAiryExtension 2 z
    else normalizedAiryExtension 3 z

def normalizedAiryRExtension (j : Fin 4) (z : ℂ) : Mat2 :=
  normalizedAirySigma3 * normalizedAiryExtension j z * normalizedAirySigma1

def normalizedAiryR (z : ℂ) : Mat2 :=
  normalizedAirySigma3 * normalizedAiryF z * normalizedAirySigma1

def normalizedAiryFJump (j : Fin 4) : Mat2 := ![airySPlus, airySMinus, airySPlus, airySCut] j
def normalizedAiryRJump (j : Fin 4) : Mat2 := ![airySMinus, airySPlus, airySMinus, airySCut] j

def normalizedAiryContour : Set ℂ :=
  {z | ∃ j : Fin 4, ∃ r : ℝ, 0 ≤ r ∧ airyRayPoint j r = z}

def normalizedAiryDomain : Set ℂ := normalizedAiryContourᶜ

lemma normalizedAiryF_on_cone (j : Fin 4) {z : ℂ} (hz : z ∈ airyCone j) :
    normalizedAiryF z = normalizedAiryExtension j z := by
  fin_cases j
  · change z.im < 0 ∧ Real.sqrt 3 * z.re - z.im < 0 at hz
    simp only [normalizedAiryF, ite_eq_left hz.1, ite_eq_left hz.2]
    rfl
  · change z.im < 0 ∧ 0 < Real.sqrt 3 * z.re - z.im at hz
    simp only [normalizedAiryF, ite_eq_left hz.1, ite_eq_right (not_lt_of_gt hz.2)]
    rfl
  · change 0 < z.im ∧ 0 < Real.sqrt 3 * z.re + z.im at hz
    simp only [normalizedAiryF, ite_eq_right (not_lt_of_gt hz.1), ite_eq_left hz.2]
    rfl
  · change 0 < z.im ∧ Real.sqrt 3 * z.re + z.im < 0 at hz
    simp only [normalizedAiryF, ite_eq_right (not_lt_of_gt hz.1),
      ite_eq_right (not_lt_of_gt hz.2)]
    rfl

lemma normalizedAiryR_on_cone (j : Fin 4) {z : ℂ} (hz : z ∈ airyCone j) :
    normalizedAiryR z = normalizedAiryRExtension j z := by
  rw [normalizedAiryR, normalizedAiryF_on_cone j hz]
  rfl

lemma normalizedAirySigma1_squared : normalizedAirySigma1 * normalizedAirySigma1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizedAirySigma1, Matrix.mul_apply, Fin.sum_univ_two]

lemma normalizedAirySigma3_anticommutes (z : ℂ) :
    normalizedAirySigma3 * actualAiryA z = -(actualAiryA z * normalizedAirySigma3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizedAirySigma3, actualAiryA, Matrix.mul_apply, Fin.sum_univ_two]

lemma normalizedAiryRExtension_hasDerivAt (j : Fin 4) (z : ℂ) :
    HasDerivAt (normalizedAiryRExtension j)
      (-actualAiryA z * normalizedAiryRExtension j z) z := by
  have hh := mat2_hasDerivAt_mul
    (mat2_hasDerivAt_mul (hasDerivAt_const z normalizedAirySigma3)
      (normalizedAiryExtension_hasDerivAt j z))
    (hasDerivAt_const z normalizedAirySigma1)
  apply hh.congr_deriv
  simp only [zero_mul, zero_add, mul_zero, add_zero, normalizedAiryRExtension]
  rw [← mul_assoc normalizedAirySigma3, normalizedAirySigma3_anticommutes]
  simp only [neg_mul, mul_assoc]

lemma normalizedAiryRExtension_entire (j : Fin 4) :
    AnalyticOnNhd ℂ (normalizedAiryRExtension j) univ :=
  (show Differentiable ℂ (normalizedAiryRExtension j) from fun z =>
    (normalizedAiryRExtension_hasDerivAt j z).differentiableAt)
      |>.differentiableOn.analyticOnNhd isOpen_univ

lemma normalizedAiryF_analytic_cone (j : Fin 4) :
    AnalyticOnNhd ℂ normalizedAiryF (airyCone j) := by
  intro z hz
  apply (normalizedAiryExtension_entire j z (mem_univ z)).congr
  exact ((airyCone_isOpen j).eventually_mem hz).mono (fun w hw =>
    (normalizedAiryF_on_cone j hw).symm)

lemma normalizedAiryR_analytic_cone (j : Fin 4) :
    AnalyticOnNhd ℂ normalizedAiryR (airyCone j) := by
  intro z hz
  apply (normalizedAiryRExtension_entire j z (mem_univ z)).congr
  exact ((airyCone_isOpen j).eventually_mem hz).mono (fun w hw =>
    (normalizedAiryR_on_cone j hw).symm)

lemma normalizedAiryF_trace (j : Fin 4) (z : ℂ) :
    Tendsto normalizedAiryF (𝓝[airyCone j] z) (𝓝 (normalizedAiryExtension j z)) := by
  apply (((normalizedAiryExtension_hasDerivAt j z).continuousAt.tendsto).mono_left
    nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (normalizedAiryF_on_cone j hw).symm

lemma normalizedAiryR_trace (j : Fin 4) (z : ℂ) :
    Tendsto normalizedAiryR (𝓝[airyCone j] z) (𝓝 (normalizedAiryRExtension j z)) := by
  apply (((normalizedAiryRExtension_hasDerivAt j z).continuousAt.tendsto).mono_left
    nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (normalizedAiryR_on_cone j hw).symm

lemma normalizedAiryF_det (z : ℂ) : Matrix.det (normalizedAiryF z) = -1 := by
  unfold normalizedAiryF
  split_ifs <;> exact normalizedAiryExtension_det _ _

lemma normalizedAirySigma_det :
    Matrix.det normalizedAirySigma3 = -1 ∧ Matrix.det normalizedAirySigma1 = -1 := by
  norm_num [normalizedAirySigma3, normalizedAirySigma1, Matrix.det_fin_two]

lemma normalizedAiryR_det (z : ℂ) : Matrix.det (normalizedAiryR z) = -1 := by
  rw [normalizedAiryR, Matrix.det_mul, Matrix.det_mul, normalizedAirySigma_det.1,
    normalizedAirySigma_det.2, normalizedAiryF_det]
  norm_num

lemma normalizedAiryR_inverse (z : ℂ) :
    (-Matrix.adjugate (normalizedAiryR z)) * normalizedAiryR z = 1 ∧
      normalizedAiryR z * (-Matrix.adjugate (normalizedAiryR z)) = 1 := by
  constructor
  · simp [neg_mul, Matrix.adjugate_mul, normalizedAiryR_det]
  · simp [mul_neg, Matrix.mul_adjugate, normalizedAiryR_det]

lemma normalizedAiryF_inverse (z : ℂ) :
    (-Matrix.adjugate (normalizedAiryF z)) * normalizedAiryF z = 1 ∧
      normalizedAiryF z * (-Matrix.adjugate (normalizedAiryF z)) = 1 := by
  constructor
  · simp [neg_mul, Matrix.adjugate_mul, normalizedAiryF_det]
  · simp [mul_neg, Matrix.mul_adjugate, normalizedAiryF_det]

lemma normalizedAiry_cut_cycle :
    (airySMinus * airySPlus) * airySCut = normalizedAirySPlusInv := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [airySMinus, airySPlus, airySCut, normalizedAirySPlusInv,
      Matrix.mul_apply, Fin.sum_univ_two]

lemma normalizedAiryF_jump_values (z : ℂ) :
    normalizedAiryExtension 1 z = normalizedAiryExtension 0 z * airySPlus ∧
    normalizedAiryExtension 2 z = normalizedAiryExtension 1 z * airySMinus ∧
    normalizedAiryExtension 3 z = normalizedAiryExtension 2 z * airySPlus ∧
    normalizedAiryExtension 0 z = normalizedAiryExtension 3 z * airySCut := by
  simp only [normalizedAiryExtension, normalizedAiryConstant, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rw [mul_assoc, normalizedAirySPlus_inverse.1, mul_one]
  constructor
  · simp
  constructor
  · exact (mul_assoc _ _ _).symm
  · change actualAiryPhi0 z * normalizedAirySPlusInv =
      (actualAiryPhi0 z * (airySMinus * airySPlus)) * airySCut
    rw [mul_assoc, normalizedAiry_cut_cycle]

lemma normalizedAiry_sigma_swap :
    normalizedAirySigma1 * airySPlus * normalizedAirySigma1 = airySMinus ∧
    normalizedAirySigma1 * airySMinus * normalizedAirySigma1 = airySPlus ∧
    normalizedAirySigma1 * airySCut * normalizedAirySigma1 = airySCut := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [normalizedAirySigma1, airySPlus, airySMinus, Matrix.mul_apply, Fin.sum_univ_two]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [normalizedAirySigma1, airySPlus, airySMinus, airySCut, Matrix.mul_apply,
      Fin.sum_univ_two]

lemma normalizedAiry_conjugate_right (M J : Mat2) :
    normalizedAirySigma3 * (M * J) * normalizedAirySigma1 =
      (normalizedAirySigma3 * M * normalizedAirySigma1) *
        (normalizedAirySigma1 * J * normalizedAirySigma1) := by
  simp only [mul_assoc]
  rw [← mul_assoc normalizedAirySigma1 normalizedAirySigma1,
    normalizedAirySigma1_squared, one_mul]

lemma normalizedAiryR_jump_values (z : ℂ) :
    normalizedAiryRExtension 1 z = normalizedAiryRExtension 0 z * airySMinus ∧
    normalizedAiryRExtension 2 z = normalizedAiryRExtension 1 z * airySPlus ∧
    normalizedAiryRExtension 3 z = normalizedAiryRExtension 2 z * airySMinus ∧
    normalizedAiryRExtension 0 z = normalizedAiryRExtension 3 z * airySCut := by
  have hh := normalizedAiryF_jump_values z
  simp only [normalizedAiryRExtension]
  constructor
  · rw [hh.1, normalizedAiry_conjugate_right, normalizedAiry_sigma_swap.1]
  constructor
  · rw [hh.2.1, normalizedAiry_conjugate_right, normalizedAiry_sigma_swap.2.1]
  constructor
  · rw [hh.2.2.1, normalizedAiry_conjugate_right, normalizedAiry_sigma_swap.1]
  · rw [hh.2.2.2, normalizedAiry_conjugate_right, normalizedAiry_sigma_swap.2.2]

lemma normalizedAiryOmegaSq_explicit :
    airyOmega ^ 2 = -1 / 2 - (Real.sqrt 3 : ℂ) / 2 * I := by
  rw [airyOmega_explicit]
  ring_nf
  rw [show (Real.sqrt 3 : ℂ) ^ 2 = 3 by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), I_sq]
  ring

lemma normalizedAiry_ray_not_cone (j l : Fin 4) {r : ℝ} (hr : 0 ≤ r) :
    airyRayPoint j r ∉ airyCone l := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hm := mul_nonneg hs.le hr
  intro h
  fin_cases j <;> fin_cases l
  all_goals
    simp only [airyRayPoint] at h
    try rw [normalizedAiryOmegaSq_explicit] at h
    norm_num [airyCone, airyOmega_explicit, mul_re, mul_im, add_re, add_im] at h
  all_goals nlinarith

/-- The domain is the complement of the four ACTUAL closed rays, not an assumed partition. -/
theorem normalizedAiryDomain_iff (z : ℂ) :
    z ∈ normalizedAiryDomain ↔ ∃ j : Fin 4, z ∈ airyCone j := by
  change z ∉ normalizedAiryContour ↔ _
  constructor
  · intro hz
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    by_cases hi : z.im < 0
    · by_cases hl : Real.sqrt 3 * z.re - z.im < 0
      · exact ⟨0, hi, hl⟩
      · by_cases hp : 0 < Real.sqrt 3 * z.re - z.im
        · exact ⟨1, hi, hp⟩
        · have he : Real.sqrt 3 * z.re - z.im = 0 := by linarith
          have hre : z.re < 0 := by
            by_contra hh
            have hm := mul_nonneg hs.le (le_of_not_gt hh)
            linarith
          apply False.elim
          apply hz
          refine ⟨0, -2 * z.re, by linarith, ?_⟩
          apply Complex.ext <;>
            norm_num [airyRayPoint, normalizedAiryOmegaSq_explicit, mul_re, mul_im]
          all_goals nlinarith
    · by_cases hp : 0 < z.im
      · by_cases hl : 0 < Real.sqrt 3 * z.re + z.im
        · exact ⟨2, hp, hl⟩
        · by_cases hn : Real.sqrt 3 * z.re + z.im < 0
          · exact ⟨3, hp, hn⟩
          · have he : Real.sqrt 3 * z.re + z.im = 0 := by linarith
            have hre : z.re < 0 := by
              by_contra hh
              have hm := mul_nonneg hs.le (le_of_not_gt hh)
              linarith
            apply False.elim
            apply hz
            refine ⟨2, -2 * z.re, by linarith, ?_⟩
            apply Complex.ext <;>
              norm_num [airyRayPoint, airyOmega_explicit, mul_re, mul_im]
            all_goals nlinarith
      · have he : z.im = 0 := by linarith
        apply False.elim
        apply hz
        by_cases hre : 0 ≤ z.re
        · refine ⟨1, z.re, hre, ?_⟩
          apply Complex.ext <;> simp [airyRayPoint, he]
        · refine ⟨3, -z.re, by linarith, ?_⟩
          apply Complex.ext <;> simp [airyRayPoint, he]
  · rintro ⟨l, hl⟩ ⟨j, r, hr, he⟩
    rw [← he] at hl
    exact normalizedAiry_ray_not_cone j l hr hl

lemma normalizedAiryDomain_eq : normalizedAiryDomain = ⋃ j : Fin 4, airyCone j := by
  ext z
  simp only [normalizedAiryDomain_iff, mem_iUnion]

lemma normalizedAiryDomain_isOpen : IsOpen normalizedAiryDomain := by
  rw [normalizedAiryDomain_eq]
  exact isOpen_iUnion airyCone_isOpen

lemma normalizedAiryDomain_ne_zero {z : ℂ} (hz : z ∈ normalizedAiryDomain) : z ≠ 0 := by
  intro he
  change z ∉ normalizedAiryContour at hz
  apply hz
  exact ⟨1, 0, le_rfl, by simp [airyRayPoint, he]⟩

theorem normalizedAiryF_analytic : AnalyticOnNhd ℂ normalizedAiryF normalizedAiryDomain := by
  intro z hz
  obtain ⟨j, hj⟩ := (normalizedAiryDomain_iff z).mp hz
  exact normalizedAiryF_analytic_cone j z hj

theorem normalizedAiryR_analytic : AnalyticOnNhd ℂ normalizedAiryR normalizedAiryDomain := by
  intro z hz
  obtain ⟨j, hj⟩ := (normalizedAiryDomain_iff z).mp hz
  exact normalizedAiryR_analytic_cone j z hj

theorem normalizedAiryF_ode {z : ℂ} (hz : z ∈ normalizedAiryDomain) :
    HasDerivAt normalizedAiryF (actualAiryA z * normalizedAiryF z) z := by
  obtain ⟨j, hj⟩ := (normalizedAiryDomain_iff z).mp hz
  rw [normalizedAiryF_on_cone j hj]
  exact (normalizedAiryExtension_hasDerivAt j z).congr_of_eventuallyEq
    (((airyCone_isOpen j).eventually_mem hj).mono (fun w hw => normalizedAiryF_on_cone j hw))

theorem normalizedAiryR_ode {z : ℂ} (hz : z ∈ normalizedAiryDomain) :
    HasDerivAt normalizedAiryR (-actualAiryA z * normalizedAiryR z) z := by
  obtain ⟨j, hj⟩ := (normalizedAiryDomain_iff z).mp hz
  rw [normalizedAiryR_on_cone j hj]
  exact (normalizedAiryRExtension_hasDerivAt j z).congr_of_eventuallyEq
    (((airyCone_isOpen j).eventually_mem hj).mono (fun w hw => normalizedAiryR_on_cone j hw))

theorem normalizedAiryF_ray_traces (j : Fin 4) {r : ℝ} (hr : 0 < r) :
    NeBot (𝓝[airyCone (airyRayMinusCone j)] airyRayPoint j r) ∧
    NeBot (𝓝[airyCone (airyRayPlusCone j)] airyRayPoint j r) ∧
    Tendsto normalizedAiryF (𝓝[airyCone (airyRayMinusCone j)] airyRayPoint j r)
      (𝓝 (normalizedAiryExtension (airyRayMinusCone j) (airyRayPoint j r))) ∧
    Tendsto normalizedAiryF (𝓝[airyCone (airyRayPlusCone j)] airyRayPoint j r)
      (𝓝 (normalizedAiryExtension (airyRayPlusCone j) (airyRayPoint j r))) ∧
    normalizedAiryExtension (airyRayPlusCone j) (airyRayPoint j r) =
      normalizedAiryExtension (airyRayMinusCone j) (airyRayPoint j r) * normalizedAiryFJump j := by
  refine ⟨(airyRay_full_sides_neBot j hr).1, (airyRay_full_sides_neBot j hr).2,
    normalizedAiryF_trace _ _, normalizedAiryF_trace _ _, ?_⟩
  have h := normalizedAiryF_jump_values (airyRayPoint j r)
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem normalizedAiryR_ray_traces (j : Fin 4) {r : ℝ} (hr : 0 < r) :
    NeBot (𝓝[airyCone (airyRayMinusCone j)] airyRayPoint j r) ∧
    NeBot (𝓝[airyCone (airyRayPlusCone j)] airyRayPoint j r) ∧
    Tendsto normalizedAiryR (𝓝[airyCone (airyRayMinusCone j)] airyRayPoint j r)
      (𝓝 (normalizedAiryRExtension (airyRayMinusCone j) (airyRayPoint j r))) ∧
    Tendsto normalizedAiryR (𝓝[airyCone (airyRayPlusCone j)] airyRayPoint j r)
      (𝓝 (normalizedAiryRExtension (airyRayPlusCone j) (airyRayPoint j r))) ∧
    normalizedAiryRExtension (airyRayPlusCone j) (airyRayPoint j r) =
      normalizedAiryRExtension (airyRayMinusCone j) (airyRayPoint j r) * normalizedAiryRJump j := by
  refine ⟨(airyRay_full_sides_neBot j hr).1, (airyRay_full_sides_neBot j hr).2,
    normalizedAiryR_trace _ _, normalizedAiryR_trace _ _, ?_⟩
  have h := normalizedAiryR_jump_values (airyRayPoint j r)
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- Genuine finite behavior at the node for both new actual models. -/
theorem normalizedAiry_origin_bounded :
    ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖normalizedAiryF z‖ ≤ C ∧ ‖normalizedAiryR z‖ ≤ C := by
  let H : ℂ → Bool → Fin 4 → Mat2 := fun z b j =>
    if b then normalizedAiryRExtension j z else normalizedAiryExtension j z
  have hc : Continuous H := continuous_pi (fun b => continuous_pi (fun j => by
    cases b
    · exact (show Differentiable ℂ (normalizedAiryExtension j) from fun z =>
        (normalizedAiryExtension_hasDerivAt j z).differentiableAt).continuous
    · exact (show Differentiable ℂ (normalizedAiryRExtension j) from fun z =>
        (normalizedAiryRExtension_hasDerivAt j z).differentiableAt).continuous))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) 1).image hc).isBounded.exists_norm_le
  refine ⟨C, ?_⟩
  intro z hz
  have hb (b : Bool) (j : Fin 4) : ‖H z b j‖ ≤ C := by
    apply (norm_le_pi_norm (H z b) j).trans
    apply (norm_le_pi_norm (H z) b).trans
    apply hC
    exact ⟨z, by simpa only [mem_closedBall, dist_zero_right] using hz, rfl⟩
  have hF j : ‖normalizedAiryExtension j z‖ ≤ C := hb false j
  have hR j : ‖normalizedAiryRExtension j z‖ ≤ C := hb true j
  unfold normalizedAiryR normalizedAiryF
  split_ifs <;> exact ⟨hF _, hR _⟩

end WP.Analysis.ActualAiry
