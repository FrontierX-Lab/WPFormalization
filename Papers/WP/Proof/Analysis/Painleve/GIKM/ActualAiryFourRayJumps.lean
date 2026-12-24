import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualAiryFundamentalMatrix

/-! The actual four-cone Airy model, with genuine full-side traces and fixed classical jumps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.ActualAiry
open Complex Set Filter Metric Matrix
open WP.Analysis.PainleveKapaevActual WP.Analysis.PainleveSpectralActual
open WP.Analysis.PainleveSpectralParameter
open scoped Topology Matrix.Norms.Elementwise

/-- Exact linear half-plane descriptions of the four original open angular cones. -/
def airyCone (j : Fin 4) : Set ℂ :=
  ![{z | z.im < 0 ∧ Real.sqrt 3 * z.re - z.im < 0},
    {z | z.im < 0 ∧ 0 < Real.sqrt 3 * z.re - z.im},
    {z | 0 < z.im ∧ 0 < Real.sqrt 3 * z.re + z.im},
    {z | 0 < z.im ∧ Real.sqrt 3 * z.re + z.im < 0}] j

def airySPlus : Mat2 := !![1, I; 0, 1]
def airySMinus : Mat2 := !![1, 0; I, 1]
def airySCut : Mat2 := !![0, -I; -I, 0]
def airySectorConstant (j : Fin 4) : Mat2 :=
  ![1, airySMinus, airySMinus * airySPlus, airySMinus * airySPlus * airySMinus] j

def actualAirySectorFrame (j : Fin 4) (z : ℂ) : Mat2 := actualAiryPhi0 z * airySectorConstant j

def actualAiryModel (z : ℂ) : Mat2 :=
  if z.im < 0 then
    if Real.sqrt 3 * z.re - z.im < 0 then actualAirySectorFrame 0 z else actualAirySectorFrame 1 z
  else
    if 0 < Real.sqrt 3 * z.re + z.im then actualAirySectorFrame 2 z else actualAirySectorFrame 3 z

lemma airyCone_isOpen (j : Fin 4) : IsOpen (airyCone j) := by
  have hneg : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
  have hpos : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have h1 : IsOpen {z : ℂ | Real.sqrt 3 * z.re - z.im < 0} :=
    isOpen_lt ((continuous_const.mul continuous_re).sub continuous_im) continuous_const
  have h2 : IsOpen {z : ℂ | 0 < Real.sqrt 3 * z.re - z.im} :=
    isOpen_lt continuous_const ((continuous_const.mul continuous_re).sub continuous_im)
  have h3 : IsOpen {z : ℂ | 0 < Real.sqrt 3 * z.re + z.im} :=
    isOpen_lt continuous_const ((continuous_const.mul continuous_re).add continuous_im)
  have h4 : IsOpen {z : ℂ | Real.sqrt 3 * z.re + z.im < 0} :=
    isOpen_lt ((continuous_const.mul continuous_re).add continuous_im) continuous_const
  fin_cases j
  · convert! hneg.inter h1 using 1
  · convert! hneg.inter h2 using 1
  · convert! hpos.inter h3 using 1
  · convert! hpos.inter h4 using 1

lemma actualAiryModel_on_cone (j : Fin 4) {z : ℂ} (hz : z ∈ airyCone j) :
    actualAiryModel z = actualAirySectorFrame j z := by
  fin_cases j
  · change z.im < 0 ∧ Real.sqrt 3 * z.re - z.im < 0 at hz
    simp only [actualAiryModel, ite_eq_left hz.1, ite_eq_left hz.2]
    rfl
  · change z.im < 0 ∧ 0 < Real.sqrt 3 * z.re - z.im at hz
    simp only [actualAiryModel, ite_eq_left hz.1, ite_eq_right (not_lt_of_gt hz.2)]
    rfl
  · change 0 < z.im ∧ 0 < Real.sqrt 3 * z.re + z.im at hz
    simp only [actualAiryModel, ite_eq_right (not_lt_of_gt hz.1), ite_eq_left hz.2]
    rfl
  · change 0 < z.im ∧ Real.sqrt 3 * z.re + z.im < 0 at hz
    simp only [actualAiryModel, ite_eq_right (not_lt_of_gt hz.1), ite_eq_right (not_lt_of_gt
      hz.2)]
    rfl

lemma actualAirySectorFrame_hasDerivAt (j : Fin 4) (z : ℂ) :
    HasDerivAt (actualAirySectorFrame j) (actualAiryA z * actualAirySectorFrame j z) z := by
  apply (mat2_hasDerivAt_mul (actualAiryPhi0_hasDerivAt z)
    (hasDerivAt_const z (airySectorConstant j))).congr_deriv
  simp only [actualAirySectorFrame, mul_zero, add_zero, mul_assoc]

lemma actualAirySectorFrame_entire (j : Fin 4) :
    AnalyticOnNhd ℂ (actualAirySectorFrame j) univ :=
  (show Differentiable ℂ (actualAirySectorFrame j) from
    fun z => (actualAirySectorFrame_hasDerivAt j z).differentiableAt)
    |>.differentiableOn.analyticOnNhd isOpen_univ

theorem actualAiryModel_analytic (j : Fin 4) : AnalyticOnNhd ℂ actualAiryModel (airyCone j) := by
  intro z hz
  apply (actualAirySectorFrame_entire j z (mem_univ z)).congr
  exact ((airyCone_isOpen j).eventually_mem hz).mono (fun w hw =>
    (actualAiryModel_on_cone j hw).symm)

/-- The complete cone filter, not a chosen normal sequence. -/
theorem actualAiryModel_trace (j : Fin 4) (z : ℂ) :
    Tendsto actualAiryModel (𝓝[airyCone j] z) (𝓝 (actualAirySectorFrame j z)) := by
  apply (((actualAirySectorFrame_hasDerivAt j z).continuousAt.tendsto).mono_left
    nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (actualAiryModel_on_cone j hw).symm

lemma airySectorConstant_det (j : Fin 4) : Matrix.det (airySectorConstant j) = 1 := by
  fin_cases j <;> simp [airySectorConstant, airySMinus, airySPlus, Matrix.det_fin_two]

theorem actualAirySectorFrame_det (j : Fin 4) (z : ℂ) :
    Matrix.det (actualAirySectorFrame j z) = -1 := by
  rw [actualAirySectorFrame, Matrix.det_mul, actualAiryPhi0_det, airySectorConstant_det, mul_one]

lemma airyCut_cycle : (airySMinus * airySPlus * airySMinus) * airySCut = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [airySMinus, airySPlus, airySCut, Matrix.mul_apply, Fin.sum_univ_two]

theorem actualAiryModel_jump_values (z : ℂ) :
    actualAirySectorFrame 1 z = actualAirySectorFrame 0 z * airySMinus ∧
    actualAirySectorFrame 2 z = actualAirySectorFrame 1 z * airySPlus ∧
    actualAirySectorFrame 3 z = actualAirySectorFrame 2 z * airySMinus ∧
    actualAirySectorFrame 0 z = actualAirySectorFrame 3 z * airySCut := by
  simp only [actualAirySectorFrame, airySectorConstant, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · simp
  constructor
  · exact (mul_assoc _ _ _).symm
  constructor
  · exact (mul_assoc _ _ _).symm
  · change actualAiryPhi0 z * 1 =
      (actualAiryPhi0 z * (airySMinus * airySPlus * airySMinus)) * airySCut
    rw [mul_assoc, airyCut_cycle, mul_one]

lemma airySCut_original : airySCut = (-I) • (!![0, 1; 1, 0] : Mat2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [airySCut]

lemma airyCone_approach_neBot (j : Fin 4) (z v : ℂ)
    (hv : ∀ ε : ℝ, 0 < ε → z + (ε : ℂ) * v ∈ airyCone j) : NeBot (𝓝[airyCone j] z) := by
  have ht : Tendsto (fun ε : ℝ => z + (ε : ℂ) * v) (𝓝[>] 0) (𝓝[airyCone j] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have he := ((Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mul_const
      v).const_add z
      simpa only [ofReal_zero, zero_mul, add_zero] using he.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hv ε hε
  exact ht.neBot

/-- The actual ray boundary points in their original order -2π/3,0,2π/3,π. -/
def airyRayPoint (j : Fin 4) (r : ℝ) : ℂ :=
  ![airyOmega ^ 2 * r, (r : ℂ), airyOmega * r, -(r : ℂ)] j

/-- Minus/plus cones for each outward ray; the negative-axis plus side is below. -/
def airyRayMinusCone (j : Fin 4) : Fin 4 := ![0, 1, 2, 3] j
def airyRayPlusCone (j : Fin 4) : Fin 4 := ![1, 2, 3, 0] j

theorem airyRay_full_sides_neBot (j : Fin 4) {r : ℝ} (hr : 0 < r) :
    NeBot (𝓝[airyCone (airyRayMinusCone j)] airyRayPoint j r) ∧
      NeBot (𝓝[airyCone (airyRayPlusCone j)] airyRayPoint j r) := by
  have hs : 1 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hω2 : airyOmega ^ 2 = -1 / 2 - (Real.sqrt 3 : ℂ) / 2 * I := by
    rw [airyOmega_explicit]
    ring_nf
    rw [show (Real.sqrt 3 : ℂ) ^ 2 = 3 by exact_mod_cast hsq, I_sq]
    ring
  fin_cases j
  · constructor
    · apply airyCone_approach_neBot _ _ (-1)
      intro ε hε
      change _ < 0 ∧ _ < 0
      simp only [airyRayPoint, hω2]
      norm_num [add_re, add_im, mul_re, mul_im]
      constructor <;> nlinarith
    · apply airyCone_approach_neBot _ _ 1
      intro ε hε
      change _ < 0 ∧ 0 < _
      simp only [airyRayPoint, hω2]
      norm_num [add_re, add_im, mul_re, mul_im]
      constructor <;> nlinarith
  · constructor
    · apply airyCone_approach_neBot _ _ (-I)
      intro ε hε
      change _ < 0 ∧ 0 < _
      norm_num [airyRayPoint, airyRayMinusCone, add_re, add_im, mul_re, mul_im]
      constructor <;> nlinarith
    · apply airyCone_approach_neBot _ _ I
      intro ε hε
      change 0 < _ ∧ 0 < _
      norm_num [airyRayPoint, airyRayPlusCone, add_re, add_im, mul_re, mul_im]
      constructor <;> nlinarith
  · constructor
    · apply airyCone_approach_neBot _ _ 1
      intro ε hε
      change 0 < _ ∧ 0 < _
      norm_num [airyRayPoint, airyRayMinusCone, airyOmega_explicit, add_re, add_im, mul_re,
        mul_im]
      constructor <;> nlinarith
    · apply airyCone_approach_neBot _ _ (-1)
      intro ε hε
      change 0 < _ ∧ _ < 0
      norm_num [airyRayPoint, airyRayPlusCone, airyOmega_explicit, add_re, add_im, mul_re, mul_im]
      constructor <;> nlinarith
  · constructor
    · apply airyCone_approach_neBot _ _ (-1 + I)
      intro ε hε
      change 0 < _ ∧ _ < 0
      norm_num [airyRayPoint, airyRayMinusCone, add_re, add_im, mul_re, mul_im]
      constructor <;> nlinarith
    · apply airyCone_approach_neBot _ _ (-1 - I)
      intro ε hε
      change _ < 0 ∧ _ < 0
      norm_num [airyRayPoint, airyRayPlusCone, add_re, add_im, mul_re, mul_im]
      constructor <;> nlinarith

/-- Actual full two-sided model traces and the original outward-oriented jump matrices. -/
theorem actualAiryModel_ray_traces (j : Fin 4) {r : ℝ} (hr : 0 < r) :
    Tendsto actualAiryModel (𝓝[airyCone (airyRayMinusCone j)] airyRayPoint j r)
      (𝓝 (actualAirySectorFrame (airyRayMinusCone j) (airyRayPoint j r))) ∧
    Tendsto actualAiryModel (𝓝[airyCone (airyRayPlusCone j)] airyRayPoint j r)
      (𝓝 (actualAirySectorFrame (airyRayPlusCone j) (airyRayPoint j r))) ∧
    actualAirySectorFrame (airyRayPlusCone j) (airyRayPoint j r) =
      actualAirySectorFrame (airyRayMinusCone j) (airyRayPoint j r) *
        (![airySMinus, airySPlus, airySMinus, airySCut] j) := by
  have _hnb := airyRay_full_sides_neBot j hr
  refine ⟨actualAiryModel_trace _ _, actualAiryModel_trace _ _, ?_⟩
  have h := actualAiryModel_jump_values (airyRayPoint j r)
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem actualAiryModel_det (z : ℂ) : Matrix.det (actualAiryModel z) = -1 := by
  unfold actualAiryModel
  split_ifs <;> exact actualAirySectorFrame_det _ _

/-- Finite behavior at the turning-point node is proved from the actual entire frames. -/
theorem actualAiryModel_origin_bounded :
    ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖actualAiryModel z‖ ≤ C := by
  let F : ℂ → Fin 4 → Mat2 := fun z j => actualAirySectorFrame j z
  have hc : Continuous F := continuous_pi (fun j =>
    (show Differentiable ℂ (actualAirySectorFrame j) from
      fun z => (actualAirySectorFrame_hasDerivAt j z).differentiableAt).continuous)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) 1).image hc).isBounded.exists_norm_le
  refine ⟨C, ?_⟩
  intro z hz
  have hb (j : Fin 4) : ‖actualAirySectorFrame j z‖ ≤ C := by
    apply (norm_le_pi_norm (F z) j).trans
    apply hC
    exact ⟨z, by simpa only [mem_closedBall, dist_zero_right] using hz, rfl⟩
  unfold actualAiryModel
  split_ifs <;> exact hb _

end WP.Analysis.ActualAiry
