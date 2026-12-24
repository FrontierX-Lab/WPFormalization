import Papers.WP.Proof.Analysis.Painleve.CCH.ActualPositivePrefixTransport
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The actual fourth positive piece crosses u=0. Positive epsilon weights
control its true root; no zero-parameter inverse-root integrability is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveCriticalSegment
open Complex Set Filter Metric MeasureTheory
open PainlevePositivePrefix PainleveNativeElliptic PainleveNote9FullDomain
open PainleveNativeNote9Graph PainleveNativeContourVariation
open scoped Topology

def criticalA (t : ℝ) : ℝ := (1 - 4 * t) / 3
def criticalCoordinate (t : ℝ) : ℂ := (criticalA t : ℂ) * (1 + I)
def criticalVelocity : ℂ := (-4 / 3 : ℂ) * (1 + I)
def criticalWeight (ε t : ℝ) : ℝ := Real.sqrt (‖criticalCoordinate t‖ ^ 2 + ε)
def criticalReferenceRoot (σ : ℂ) (t : ℝ) : ℂ := sqrt (nativeCubic (criticalCoordinate t) σ)

theorem criticalCoordinate_original (t : ℝ) :
    criticalCoordinate t = positivePieceCoordinate 3 t := by
  change _ = note9Point 4 1 (1 - t)
  norm_num [criticalCoordinate, criticalA, note9Point, note9Real, note9Height,
    note9X, note9Y, contourWeight_one]
  ring

theorem criticalReferenceRoot_original (σ : ℂ) (t : ℝ) :
    criticalReferenceRoot σ t = positivePieceRoot 3 σ t := by
  rw [criticalReferenceRoot, criticalCoordinate_original]
  change sqrt (nativeCubic (note9Point 4 1 (1 - t)) σ) =
    -(-sqrt (nativeCubic (note9Point 4 1 (1 - t)) σ))
  rw [neg_neg]

lemma criticalA_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    criticalA t ∈ Icc (-1 : ℝ) (1 / 3) := by
  dsimp [criticalA]
  constructor <;> linarith [ht.1, ht.2]

lemma criticalCoordinate_norm_sq (t : ℝ) : ‖criticalCoordinate t‖ ^ 2 = 2 * criticalA t ^ 2 := by
  rw [Complex.sq_norm]
  simp [criticalCoordinate, Complex.normSq_apply]
  ring

lemma criticalCoordinate_norm_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖criticalCoordinate t‖ ≤ 2 := by
  have ha := criticalA_mem ht
  have hsq := criticalCoordinate_norm_sq t
  nlinarith [norm_nonneg (criticalCoordinate t),
    mul_nonneg (by linarith [ha.1] : 0 ≤ criticalA t + 1)
    (by linarith [ha.2] : 0 ≤ 1 - criticalA t)]

lemma criticalCoordinate_hasDerivAt (t : ℝ) :
    HasDerivAt criticalCoordinate criticalVelocity t := by
  have hd : HasDerivAt (fun z : ℂ => (1 - 4 * z) / 3 * (1 + I)) criticalVelocity (t : ℂ) := by
    convert ((((hasDerivAt_id (t : ℂ)).const_mul 4).const_sub 1).div_const 3).mul_const
      (1 + I) using 1 <;> norm_num [criticalVelocity]
  convert hd.comp_ofReal using 1
  funext u
  simp [criticalCoordinate, criticalA]


lemma criticalRadicand_coordinates (t : ℝ) :
    (nativeCubic (criticalCoordinate t) 0).re = -2 / 3 * criticalA t ^ 3 ∧
    (nativeCubic (criticalCoordinate t) 0).im = 2 * criticalA t ^ 2 + 2 / 3 * criticalA t ^ 3 := by
  simp [nativeCubic, criticalCoordinate, pow_succ, Complex.mul_re, Complex.mul_im]
  constructor <;> ring

lemma criticalRadicand_im_lower {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (2 / 3 : ℝ) * ‖criticalCoordinate t‖ ^ 2 ≤ (nativeCubic (criticalCoordinate t) 0).im := by
  rw [(criticalRadicand_coordinates t).2, criticalCoordinate_norm_sq]
  have ha := criticalA_mem ht
  nlinarith [mul_nonneg (sq_nonneg (criticalA t)) (by linarith [ha.1] : 0 ≤ criticalA t + 1)]

lemma criticalRadicand_norm_upper {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖nativeCubic (criticalCoordinate t) 0‖ ≤ 2 * ‖criticalCoordinate t‖ ^ 2 := by
  have he : nativeCubic (criticalCoordinate t) 0 = criticalCoordinate t ^ 2 *
      (1 + criticalCoordinate t / 3) := by unfold nativeCubic; ring
  rw [he, norm_mul, norm_pow]
  have hh := norm_add_le (1 : ℂ) (criticalCoordinate t / 3)
  rw [norm_one, norm_div] at hh
  norm_num only [Complex.norm_ofNat] at hh
  have hn : ‖1 + criticalCoordinate t / 3‖ ≤ 2 := by
    linarith [criticalCoordinate_norm_le ht]
  nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg ‖criticalCoordinate t‖)]

lemma criticalWeight_pos {ε t : ℝ} (hε : 0 < ε) : 0 < criticalWeight ε t :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ‖criticalCoordinate t‖])

lemma criticalWeight_sq {ε t : ℝ} (hε : 0 < ε) :
    criticalWeight ε t ^ 2 = ‖criticalCoordinate t‖ ^ 2 + ε :=
  Real.sq_sqrt (by nlinarith [sq_nonneg ‖criticalCoordinate t‖])

lemma criticalReferenceRoot_square (σ : ℂ) (t : ℝ) :
    criticalReferenceRoot σ t ^ 2 = nativeCubic (criticalCoordinate t) σ :=
  Complex.cpow_ofNat_inv_pow _ 2

/-- The fixed sector is sufficient for the actual centered sigma tending
in the positive imaginary direction. It imposes no condition on dynamic S. -/
theorem criticalReferenceRoot_weight_bounds {σ : ℂ} (hσ : 0 < ‖σ‖)
    (hsector : ‖σ‖ ≤ 2 * σ.im) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    criticalWeight ‖σ‖ t / 2 ≤ ‖criticalReferenceRoot σ t‖ ∧
      ‖criticalReferenceRoot σ t‖ ≤ 2 * criticalWeight ‖σ‖ t := by
  have he : nativeCubic (criticalCoordinate t) σ = nativeCubic (criticalCoordinate t) 0 + σ := by
    unfold nativeCubic
    ring
  have hn : ‖criticalReferenceRoot σ t‖ ^ 2 = ‖nativeCubic (criticalCoordinate t) σ‖ := by
    rw [← criticalReferenceRoot_square, norm_pow]
  have hl : (2 / 3 : ℝ) * ‖criticalCoordinate t‖ ^ 2 + σ.im ≤
      ‖nativeCubic (criticalCoordinate t) σ‖ := by
    have hi := (le_abs_self (nativeCubic (criticalCoordinate t) σ).im).trans
      (Complex.abs_im_le_norm _)
    have himEq : (nativeCubic (criticalCoordinate t) σ).im =
        (nativeCubic (criticalCoordinate t) 0).im + σ.im := by rw [he, Complex.add_im]
    rw [himEq] at hi
    linarith [criticalRadicand_im_lower ht]
  have hu : ‖nativeCubic (criticalCoordinate t) σ‖ ≤
      2 * ‖criticalCoordinate t‖ ^ 2 + ‖σ‖ := by
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (criticalRadicand_norm_upper ht) (le_refl ‖σ‖))
  have hw := criticalWeight_sq (t := t) hσ
  have hwp := criticalWeight_pos (t := t) hσ
  constructor <;> nlinarith [norm_nonneg (criticalReferenceRoot σ t),
    sq_nonneg ‖criticalCoordinate t‖]

lemma complex_sqrt_first_quadrant {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ (sqrt z).re ∧ 0 ≤ (sqrt z).im := by
  constructor
  · rw [Complex.sqrt, Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  · rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_sqrt hz]
    exact Real.sqrt_nonneg _

lemma first_quadrant_sum_norm_lower {u v : ℂ}
    (hur : 0 ≤ u.re) (hui : 0 ≤ u.im) (hvr : 0 ≤ v.re) (hvi : 0 ≤ v.im) :
    ‖u‖ ≤ ‖u + v‖ := by
  have he : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 +
      2 * (u.re * v.re + u.im * v.im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  nlinarith [norm_nonneg u, norm_nonneg (u + v), sq_nonneg ‖v‖,
    mul_nonneg hur hvr, mul_nonneg hui hvi]

lemma exists_critical_factor_disk : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧
    ∀ q : ℂ, ‖q‖ ≤ η → ‖prefixRootFactor q - 1‖ ≤ 1 / 4 := by
  obtain ⟨δ, hδ, hh⟩ := Metric.continuousAt_iff.mp prefixRootFactor_continuousAt_zero
    (1 / 4) (by norm_num)
  refine ⟨min (δ / 2) (1 / 4), lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
  intro q hq
  have hdist : dist q 0 < δ := by
    rw [dist_zero_right]
    exact (hq.trans (min_le_left _ _)).trans_lt (by linarith)
  simpa only [prefixRootFactor_zero, dist_eq_norm] using (hh hdist).le

lemma critical_factor_bounds {q : ℂ} (hq : ‖prefixRootFactor q - 1‖ ≤ 1 / 4) :
    (1 / 2 : ℝ) ≤ (prefixRootFactor q).re ∧ ‖prefixRootFactor q‖ ≤ 2 := by
  have hr := (abs_le.mp ((Complex.abs_re_le_norm (prefixRootFactor q - 1)).trans hq)).1
  simp only [Complex.sub_re, Complex.one_re] at hr
  have hn := norm_add_le (prefixRootFactor q - 1) (1 : ℂ)
  rw [sub_add_cancel, norm_one] at hn
  constructor <;> linarith

def criticalAnchoredRoot (σ : ℂ) (t : ℝ) (Δ : ℂ) : ℂ :=
  prefixAnchoredRoot (criticalReferenceRoot σ t) 1 Δ

lemma criticalAnchoredRoot_square {σ : ℂ} (hσ : 0 < ‖σ‖)
    (hsector : ‖σ‖ ≤ 2 * σ.im) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (Δ : ℂ) :
    criticalAnchoredRoot σ t Δ ^ 2 = nativeCubic (criticalCoordinate t) (σ + Δ) := by
  have hw := criticalWeight_pos (t := t) hσ
  have hr := (criticalReferenceRoot_weight_bounds hσ hsector ht).1
  have hrn : criticalReferenceRoot σ t ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [criticalAnchoredRoot, prefixAnchoredRoot_square hrn (by norm_num),
    criticalReferenceRoot_square, div_one]
  unfold nativeCubic
  ring

lemma criticalAnchoredRoot_weight_bounds {σ Δ : ℂ} (hσ : 0 < ‖σ‖)
    (hsector : ‖σ‖ ≤ 2 * σ.im) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hq : ‖prefixRootFactor (Δ / criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4) :
    criticalWeight ‖σ‖ t / 4 ≤ ‖criticalAnchoredRoot σ t Δ‖ ∧
      ‖criticalAnchoredRoot σ t Δ‖ ≤ 4 * criticalWeight ‖σ‖ t := by
  have hf := critical_factor_bounds hq
  have hrl := (criticalReferenceRoot_weight_bounds hσ hsector ht).1
  have hru := (criticalReferenceRoot_weight_bounds hσ hsector ht).2
  have hl := prefixAnchoredRoot_norm_lower (r := criticalReferenceRoot σ t)
    (x := (1 : ℂ)) (B := Δ) (by simpa only [one_mul] using hf.1)
  have hw := criticalWeight_pos (t := t) hσ
  constructor
  · change criticalWeight ‖σ‖ t / 4 ≤
      ‖prefixAnchoredRoot (criticalReferenceRoot σ t) 1 Δ‖
    linarith
  · rw [criticalAnchoredRoot, prefixAnchoredRoot, norm_mul]
    simp only [one_mul]
    nlinarith [mul_le_mul hru hf.2 (norm_nonneg _) (by linarith : 0 ≤ 2 * criticalWeight ‖σ‖ t)]

lemma criticalAnchoredRoot_difference {σ Δ E : ℂ} (hσ : 0 < ‖σ‖)
    (hsector : ‖σ‖ ≤ 2 * σ.im) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hΔ : ‖prefixRootFactor (Δ / criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4)
    (hE : ‖prefixRootFactor (E / criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4) :
    ‖criticalAnchoredRoot σ t Δ - criticalAnchoredRoot σ t E‖ ≤
      2 * ‖Δ - E‖ / criticalWeight ‖σ‖ t := by
  have hw := criticalWeight_pos (t := t) hσ
  have hr := (criticalReferenceRoot_weight_bounds hσ hsector ht).1
  have hrp : 0 < ‖criticalReferenceRoot σ t‖ := by linarith
  have hfΔ := (critical_factor_bounds hΔ).1
  have hfE := (critical_factor_bounds hE).1
  have hh := prefixAnchoredRoot_lipschitz (norm_pos_iff.mp hrp) (x := (1 : ℂ))
    (by norm_num) (B := Δ) (C := E)
    (by simpa only [one_mul] using hfΔ) (by simpa only [one_mul] using hfE)
  simp only [norm_one, one_mul] at hh
  apply hh.trans
  calc
    _ ≤ ‖Δ - E‖ / (criticalWeight ‖σ‖ t / 2) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hr
    _ = _ := by field_simp

lemma criticalAnchoredRoot_inverse_difference {σ Δ E : ℂ} (hσ : 0 < ‖σ‖)
    (hsector : ‖σ‖ ≤ 2 * σ.im) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hΔ : ‖prefixRootFactor (Δ / criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4)
    (hE : ‖prefixRootFactor (E / criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4) :
    ‖(criticalAnchoredRoot σ t Δ)⁻¹ - (criticalAnchoredRoot σ t E)⁻¹‖ ≤
      32 * ‖Δ - E‖ / criticalWeight ‖σ‖ t ^ 3 := by
  have hw := criticalWeight_pos (t := t) hσ
  have hdl := (criticalAnchoredRoot_weight_bounds hσ hsector ht hΔ).1
  have hel := (criticalAnchoredRoot_weight_bounds hσ hsector ht hE).1
  have hdn : criticalAnchoredRoot σ t Δ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hen : criticalAnchoredRoot σ t E ≠ 0 := norm_pos_iff.mp (by linarith)
  have hp : criticalWeight ‖σ‖ t ^ 2 / 16 ≤
      ‖criticalAnchoredRoot σ t Δ‖ * ‖criticalAnchoredRoot σ t E‖ := by
    nlinarith [mul_le_mul hdl hel (by positivity) (norm_nonneg _)]
  have hprod : 0 < ‖criticalAnchoredRoot σ t Δ‖ * ‖criticalAnchoredRoot σ t E‖ :=
    mul_pos (norm_pos_iff.mpr hdn) (norm_pos_iff.mpr hen)
  rw [show ‖(criticalAnchoredRoot σ t Δ)⁻¹ - (criticalAnchoredRoot σ t E)⁻¹‖ =
      ‖criticalAnchoredRoot σ t Δ - criticalAnchoredRoot σ t E‖ /
        (‖criticalAnchoredRoot σ t Δ‖ * ‖criticalAnchoredRoot σ t E‖) from by
      simpa only [dist_eq_norm] using dist_inv_inv₀ hdn hen]
  calc
    _ ≤ (2 * ‖Δ - E‖ / criticalWeight ‖σ‖ t) /
        (‖criticalAnchoredRoot σ t Δ‖ * ‖criticalAnchoredRoot σ t E‖) :=
      div_le_div_of_nonneg_right (criticalAnchoredRoot_difference hσ hsector ht hΔ hE) hprod.le
    _ ≤ (2 * ‖Δ - E‖ / criticalWeight ‖σ‖ t) / (criticalWeight ‖σ‖ t ^ 2 / 16) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hp
    _ = _ := by field_simp; ring

lemma criticalAnchoredRoot_zero_neighbour {σ Δ : ℂ} (hσ : 0 < ‖σ‖)
    (hsector : ‖σ‖ ≤ 2 * σ.im) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hq : ‖prefixRootFactor (Δ / criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4) :
    ‖criticalAnchoredRoot σ t Δ - criticalReferenceRoot 0 t‖ ≤
      4 * ‖σ + Δ‖ / criticalWeight ‖σ‖ t := by
  have hw := criticalWeight_pos (t := t) hσ
  have hrl := (criticalReferenceRoot_weight_bounds hσ hsector ht).1
  have hP0 : 0 ≤ (nativeCubic (criticalCoordinate t) 0).im :=
    le_trans (by positivity) (criticalRadicand_im_lower ht)
  have hPs : 0 ≤ (nativeCubic (criticalCoordinate t) σ).im := by
    have he : nativeCubic (criticalCoordinate t) σ = nativeCubic (criticalCoordinate t) 0 + σ := by
      unfold nativeCubic
      ring
    rw [he, Complex.add_im]
    linarith
  have hσq := complex_sqrt_first_quadrant hPs
  have h0q := complex_sqrt_first_quadrant hP0
  have hs := first_quadrant_sum_norm_lower hσq.1 hσq.2 h0q.1 h0q.2
  change ‖criticalReferenceRoot σ t‖ ≤ ‖criticalReferenceRoot σ t + criticalReferenceRoot 0 t‖ at hs
  have hclose : ‖criticalAnchoredRoot σ t Δ - criticalReferenceRoot σ t‖ ≤
      ‖criticalReferenceRoot σ t‖ / 4 := by
    have he : criticalAnchoredRoot σ t Δ - criticalReferenceRoot σ t =
        criticalReferenceRoot σ t * (prefixRootFactor (Δ / criticalReferenceRoot σ t ^ 2) - 1) := by
      simp only [criticalAnchoredRoot, prefixAnchoredRoot, one_mul]
      ring
    rw [he, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left hq (norm_nonneg (criticalReferenceRoot σ t))]
  have hsum : criticalWeight ‖σ‖ t / 4 ≤
      ‖criticalAnchoredRoot σ t Δ + criticalReferenceRoot 0 t‖ := by
    have hh := norm_sub_norm_le (criticalReferenceRoot σ t + criticalReferenceRoot 0 t)
      (criticalReferenceRoot σ t - criticalAnchoredRoot σ t Δ)
    have he : criticalReferenceRoot σ t + criticalReferenceRoot 0 t -
        (criticalReferenceRoot σ t - criticalAnchoredRoot σ t Δ) =
        criticalAnchoredRoot σ t Δ + criticalReferenceRoot 0 t := by ring
    rw [he, norm_sub_rev] at hh
    linarith
  have heq : (criticalAnchoredRoot σ t Δ - criticalReferenceRoot 0 t) *
      (criticalAnchoredRoot σ t Δ + criticalReferenceRoot 0 t) = σ + Δ := by
    have hR := criticalAnchoredRoot_square hσ hsector ht Δ
    have h0 := criticalReferenceRoot_square 0 t
    unfold nativeCubic at hR h0
    linear_combination hR - h0
  have hn := congrArg norm heq
  rw [norm_mul] at hn
  apply (le_div_iff₀ hw).mpr
  nlinarith [mul_le_mul_of_nonneg_left hsum
    (norm_nonneg (criticalAnchoredRoot σ t Δ - criticalReferenceRoot 0 t))]

lemma criticalA_hasDerivAt (t : ℝ) : HasDerivAt criticalA (-4 / 3) t := by
  unfold criticalA
  convert (((hasDerivAt_id t).const_mul 4).const_sub 1).div_const 3 using 1 <;> norm_num

def criticalY (t : ℝ) : ℝ := Real.sqrt 2 * criticalA t
def criticalSpeed : ℝ := 4 * Real.sqrt 2 / 3

lemma criticalSpeed_pos : 0 < criticalSpeed := by unfold criticalSpeed; positivity

lemma criticalY_hasDerivAt (t : ℝ) : HasDerivAt criticalY (-criticalSpeed) t := by
  convert (criticalA_hasDerivAt t).const_mul (Real.sqrt 2) using 1
  · rfl
  · unfold criticalSpeed
    ring

lemma criticalWeight_eq (ε t : ℝ) : criticalWeight ε t = Real.sqrt (criticalY t ^ 2 + ε) := by
  unfold criticalWeight criticalY
  rw [criticalCoordinate_norm_sq, mul_pow, Real.sq_sqrt (by norm_num)]

lemma criticalVelocity_norm : ‖criticalVelocity‖ = criticalSpeed := by
  unfold criticalVelocity criticalSpeed
  rw [norm_mul]
  have hi : ‖(1 : ℂ) + I‖ = Real.sqrt 2 := by
    norm_num [Complex.norm_def, Complex.normSq_apply]
  rw [hi]
  norm_num
  ring

lemma inverse_cube_primitive_hasDerivAt {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    HasDerivAt (fun z : ℝ => z / (ε * Real.sqrt (z ^ 2 + ε)))
      (1 / Real.sqrt (y ^ 2 + ε) ^ 3) y := by
  have hpos : 0 < y ^ 2 + ε := by nlinarith [sq_nonneg y]
  have hw : 0 < Real.sqrt (y ^ 2 + ε) := Real.sqrt_pos.mpr hpos
  have hs : Real.sqrt (y ^ 2 + ε) ^ 2 = y ^ 2 + ε := Real.sq_sqrt hpos.le
  have hd : HasDerivAt (fun z : ℝ => Real.sqrt (z ^ 2 + ε))
      (y / Real.sqrt (y ^ 2 + ε)) y := by
    convert (Real.hasDerivAt_sqrt hpos.ne').comp y (((hasDerivAt_id y).pow 2).add_const ε)
      using 1
    · rfl
    · norm_num
      field_simp
  have hh := (hasDerivAt_id y).div (hd.const_mul ε) (mul_ne_zero hε.ne' hw.ne')
  convert hh using 1
  · rfl
  · change 1 / Real.sqrt (y ^ 2 + ε) ^ 3 =
      (1 * (ε * Real.sqrt (y ^ 2 + ε)) - y * (ε * (y / Real.sqrt (y ^ 2 + ε)))) /
        (ε * Real.sqrt (y ^ 2 + ε)) ^ 2
    field_simp
    nlinarith

lemma inverse_weight_primitive_hasDerivAt {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    HasDerivAt (fun z : ℝ => Real.arsinh (z / Real.sqrt ε))
      (1 / Real.sqrt (y ^ 2 + ε)) y := by
  have he : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hp : Real.sqrt ε * Real.sqrt (1 + (y / Real.sqrt ε) ^ 2) =
      Real.sqrt (y ^ 2 + ε) := by
    rw [← Real.sqrt_mul hε.le, div_pow, Real.sq_sqrt hε.le]
    congr 1
    field_simp
    ring
  have hh := (Real.hasDerivAt_arsinh (y / Real.sqrt ε)).comp y
    ((hasDerivAt_id y).div_const (Real.sqrt ε))
  convert hh using 1
  · rfl
  · rw [← hp]
    simp only [one_div, mul_inv]
    ring

lemma criticalWeight_continuous (ε : ℝ) : Continuous (criticalWeight ε) := by
  unfold criticalWeight criticalCoordinate criticalA
  fun_prop

lemma inverse_cube_primitive_bound {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    |y / (ε * Real.sqrt (y ^ 2 + ε))| ≤ 1 / ε := by
  have hw : 0 < Real.sqrt (y ^ 2 + ε) := Real.sqrt_pos.mpr (by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ y ^ 2 + ε by positivity)
  have hy : |y| ≤ Real.sqrt (y ^ 2 + ε) := by
    nlinarith [sq_abs y, abs_nonneg y]
  rw [abs_div, abs_mul, abs_of_pos hε, abs_of_pos hw]
  calc
    _ ≤ Real.sqrt (y ^ 2 + ε) / (ε * Real.sqrt (y ^ 2 + ε)) :=
      div_le_div_of_nonneg_right hy (mul_pos hε hw).le
    _ = 1 / ε := by field_simp

/-- All finite prefixes of the genuine parameterized critical piece. The
positive epsilon hypothesis is essential; no epsilon=0 integral is asserted. -/
theorem critical_inverse_cube_integral {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |∫ u : ℝ in (0 : ℝ)..t, criticalSpeed / criticalWeight ε u ^ 3| ≤ 2 / ε := by
  let F := fun u : ℝ => -(criticalY u / (ε * Real.sqrt (criticalY u ^ 2 + ε)))
  have hd (u : ℝ) : HasDerivAt F (criticalSpeed / criticalWeight ε u ^ 3) u := by
    convert (((inverse_cube_primitive_hasDerivAt hε (criticalY u)).comp u
      (criticalY_hasDerivAt u)).neg) using 1
    · rfl
    · rw [criticalWeight_eq]
      ring
  have hcont : Continuous (fun u : ℝ => criticalSpeed / criticalWeight ε u ^ 3) :=
    continuous_const.div ((criticalWeight_continuous ε).pow 3)
      (fun u => pow_ne_zero 3 (criticalWeight_pos (t := u) hε).ne')
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hcont.intervalIntegrable 0 t)
  rw [hi]
  have hF (u : ℝ) : |F u| ≤ 1 / ε := by
    simpa only [F, abs_neg] using inverse_cube_primitive_bound hε (criticalY u)
  calc
    _ ≤ |F t| + |F 0| := abs_sub _ _
    _ ≤ 1 / ε + 1 / ε := add_le_add (hF t) (hF 0)
    _ = 2 / ε := by ring

lemma arsinh_inverse_scale_bound {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    2 * Real.arsinh (Real.sqrt 2 / Real.sqrt ε) ≤ 12 * (1 + Real.log (1 / ε)) := by
  let M := Real.sqrt 2 / Real.sqrt ε
  have hep : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have he1 : Real.sqrt ε ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith⟩
  have hM : 0 ≤ M := div_nonneg (Real.sqrt_nonneg _) hep.le
  have hs2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hsM : Real.sqrt (1 + M ^ 2) ≤ 1 + M :=
    (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  have harg : M + Real.sqrt (1 + M ^ 2) ≤ 6 / Real.sqrt ε := by
    have hh : (1 + 2 * M) * Real.sqrt ε ≤ 6 := by
      have he : (1 + 2 * M) * Real.sqrt ε = Real.sqrt ε + 2 * Real.sqrt 2 := by
        dsimp [M]
        field_simp
      rw [he]
      linarith
    apply (le_div_iff₀ hep).mpr
    nlinarith [mul_le_mul_of_nonneg_right hsM hep.le]
  have hlog := Real.log_le_log (show 0 < M + Real.sqrt (1 + M ^ 2) by positivity) harg
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr hε1)
  rw [Real.log_div (by norm_num) hep.ne', Real.log_sqrt hε.le] at hlog
  have hi : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  have h6 := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 6)
  change 2 * Real.arsinh M ≤ _
  rw [Real.arsinh]
  nlinarith

/-- The logarithmic kernel bound includes every closed-prefix endpoint. -/
theorem critical_inverse_weight_integral {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ u : ℝ in (0 : ℝ)..t, criticalSpeed / criticalWeight ε u) ≤
      12 * (1 + Real.log (1 / ε)) := by
  let F := fun u : ℝ => -Real.arsinh (criticalY u / Real.sqrt ε)
  have hd (u : ℝ) : HasDerivAt F (criticalSpeed / criticalWeight ε u) u := by
    convert (((inverse_weight_primitive_hasDerivAt hε (criticalY u)).comp u
      (criticalY_hasDerivAt u)).neg) using 1
    · rfl
    · rw [criticalWeight_eq]
      ring
  have hc : Continuous (fun u : ℝ => criticalSpeed / criticalWeight ε u) :=
    continuous_const.div (criticalWeight_continuous ε) (fun u => (criticalWeight_pos hε).ne')
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hc.intervalIntegrable 0 t)
  rw [hi]
  let M := Real.sqrt 2 / Real.sqrt ε
  have hpos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hmax (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : criticalY u / Real.sqrt ε ≤ M := by
    apply div_le_div_of_nonneg_right _ hpos.le
    dsimp [criticalY]
    have ha := criticalA_mem hu
    have hh := mul_le_mul_of_nonneg_left
      (show criticalA u ≤ 1 by linarith [ha.2]) (Real.sqrt_nonneg 2)
    simpa only [mul_one] using hh
  have hmin : -M ≤ criticalY t / Real.sqrt ε := by
    dsimp only [M]
    rw [← neg_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    dsimp [criticalY]
    have ha := criticalA_mem ht
    nlinarith [mul_le_mul_of_nonneg_left ha.1 (Real.sqrt_nonneg 2)]
  have h0 := Real.arsinh_le_arsinh.mpr (hmax 0 (by norm_num))
  have ht' := Real.arsinh_le_arsinh.mpr hmin
  rw [Real.arsinh_neg] at ht'
  have hb := arsinh_inverse_scale_bound hε hε1
  dsimp only [F]
  dsimp [M] at h0 ht'
  nlinarith

lemma criticalSpeed_le_two : criticalSpeed ≤ 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold criticalSpeed
  nlinarith [Real.sqrt_nonneg 2]

/-- The positive-weight integral has an epsilon-independent bound. -/
theorem critical_weight_integral {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ u : ℝ in (0 : ℝ)..t, criticalSpeed * criticalWeight ε u) ≤ 8 := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := (8 : ℝ)) (f := fun u => criticalSpeed * criticalWeight ε u) (fun u hu => by
      have hu' : u ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le ht.1] at hu
        exact ⟨hu.1.le, hu.2.trans ht.2⟩
      have hw : criticalWeight ε u ≤ 3 := by
        have hs := criticalWeight_sq (t := u) hε
        nlinarith [criticalCoordinate_norm_le hu', norm_nonneg (criticalCoordinate u),
          (criticalWeight_pos (t := u) hε).le]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg criticalSpeed_pos.le
        (criticalWeight_pos (t := u) hε).le)]
      nlinarith [criticalSpeed_le_two, criticalSpeed_pos, criticalWeight_pos (t := u) hε])
  rw [sub_zero, abs_of_nonneg ht.1] at hh
  have hi := le_abs_self (∫ u : ℝ in (0 : ℝ)..t, criticalSpeed * criticalWeight ε u)
  rw [← Real.norm_eq_abs] at hi
  linarith [ht.2]

lemma criticalReferenceRoot_time_differentiable {σ : ℂ} (hσ : 0 < ‖σ‖)
    (hsector : ‖σ‖ ≤ 2 * σ.im) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (criticalReferenceRoot σ) t := by
  have hIm : 0 < (nativeCubic (criticalCoordinate t) σ).im := by
    have he : nativeCubic (criticalCoordinate t) σ = nativeCubic (criticalCoordinate t) 0 + σ := by
      unfold nativeCubic
      ring
    rw [he, Complex.add_im]
    have hh := criticalRadicand_im_lower ht
    nlinarith [sq_nonneg ‖criticalCoordinate t‖]
  have hd : DifferentiableAt ℝ (fun u => nativeCubic (criticalCoordinate u) σ) t := by
    have hγ := (criticalCoordinate_hasDerivAt t).differentiableAt
    unfold nativeCubic
    exact (((hγ.pow 3).div_const 3).add (hγ.pow 2)).add_const σ
  exact ((Complex.differentiableAt_sqrt (Or.inr hIm.ne')).restrictScalars ℝ).comp
    (f := fun u => nativeCubic (criticalCoordinate u) σ) t hd

lemma criticalAnchoredRoot_joint_continuousAt {σ Δ : ℂ} (hσ : 0 < ‖σ‖)
    (hsector : ‖σ‖ ≤ 2 * σ.im) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hq : ‖Δ / criticalReferenceRoot σ t ^ 2‖ ≤ 1 / 4) :
    ContinuousAt (fun p : ℝ × ℂ => criticalAnchoredRoot σ p.1 p.2) (t, Δ) := by
  have hr := (criticalReferenceRoot_time_differentiable hσ hsector ht).continuousAt
  have hw := criticalWeight_pos (t := t) hσ
  have hrl := (criticalReferenceRoot_weight_bounds hσ hsector ht).1
  have hrn : criticalReferenceRoot σ t ≠ 0 := norm_pos_iff.mp (by linarith)
  have hrc : ContinuousAt (fun p : ℝ × ℂ => criticalReferenceRoot σ p.1) (t, Δ) :=
    ContinuousAt.comp (f := fun p : ℝ × ℂ => p.1) (g := criticalReferenceRoot σ)
      (x := (t, Δ)) hr continuous_fst.continuousAt
  have hqc : ContinuousAt (fun p : ℝ × ℂ => p.2 / criticalReferenceRoot σ p.1 ^ 2) (t, Δ) :=
    continuous_snd.continuousAt.div (hrc.pow 2) (pow_ne_zero 2 hrn)
  have hreal : 0 < (1 + Δ / criticalReferenceRoot σ t ^ 2).re := by
    have hh := (abs_le.mp (Complex.abs_re_le_norm (Δ / criticalReferenceRoot σ t ^ 2))).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hfc : ContinuousAt (fun p : ℝ × ℂ => prefixRootFactor
      (p.2 / criticalReferenceRoot σ p.1 ^ 2)) (t, Δ) :=
    (Complex.continuousAt_sqrt (Or.inl hreal.le)).comp
      (f := fun p : ℝ × ℂ => 1 + p.2 / criticalReferenceRoot σ p.1 ^ 2)
      (continuousAt_const.add hqc)
  convert hrc.mul hfc using 1
  funext p
  simp only [criticalAnchoredRoot, prefixAnchoredRoot, one_mul, Pi.mul_apply]

lemma critical_speed_over_root_bound {σ Δ : ℂ} (hσ : 0 < ‖σ‖)
    (hsector : ‖σ‖ ≤ 2 * σ.im) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hq : ‖prefixRootFactor (Δ / criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4) :
    criticalSpeed / ‖criticalAnchoredRoot σ t Δ‖ ≤ 8 / Real.sqrt ‖σ‖ := by
  have hs : 0 < Real.sqrt ‖σ‖ := Real.sqrt_pos.mpr hσ
  have hw : Real.sqrt ‖σ‖ ≤ criticalWeight ‖σ‖ t := by
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖criticalCoordinate t‖])
  have hr := (criticalAnchoredRoot_weight_bounds hσ hsector ht hq).1
  have hroot : Real.sqrt ‖σ‖ / 4 ≤ ‖criticalAnchoredRoot σ t Δ‖ := by linarith
  have hrp : 0 < ‖criticalAnchoredRoot σ t Δ‖ := by linarith
  calc
    _ ≤ 2 / ‖criticalAnchoredRoot σ t Δ‖ := div_le_div_of_nonneg_right criticalSpeed_le_two hrp.le
    _ ≤ 2 / (Real.sqrt ‖σ‖ / 4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hroot
    _ = _ := by field_simp; norm_num

end WP.Analysis.PainleveCriticalSegment
