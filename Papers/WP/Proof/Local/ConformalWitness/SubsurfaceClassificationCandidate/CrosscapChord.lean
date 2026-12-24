import Vendor.SurfaceClassification.RepresentativeCarrier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! The two open subarcs of the first stock crosscap can be joined by
nonintersecting chords. The chord endpoints use the literal disk coordinates
of the original nonorientable quotient relation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology

namespace WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate

/-- The parameter stays in the interior of the original paired side. -/
def crosscapParameter (y : ℝ) : ℝ := 1 / 2 + Real.arctan y / (2 * Real.pi)

lemma crosscapParameter_bounds (y : ℝ) : 1 / 4 < crosscapParameter y ∧
    crosscapParameter y < 3 / 4 := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hlo := (lt_div_iff₀ hp).mpr (show -(1 / 4 : ℝ) * (2 * Real.pi) < Real.arctan y by
    linarith [Real.neg_pi_div_two_lt_arctan y])
  have hhi := (div_lt_iff₀ hp).mpr (show Real.arctan y < (1 / 4 : ℝ) * (2 * Real.pi) by
    linarith [Real.arctan_lt_pi_div_two y])
  unfold crosscapParameter
  constructor <;> linarith

lemma crosscapParameter_neg (y : ℝ) : crosscapParameter (-y) = 1 - crosscapParameter y := by
  simp only [crosscapParameter, Real.arctan_neg, neg_div]
  ring

lemma crosscapParameter_injective : Function.Injective crosscapParameter := by
  intro x y h
  apply Real.arctan_injective
  apply (div_left_inj' (by positivity : 2 * Real.pi ≠ 0)).mp
  exact add_left_cancel h

private def angle (N y : ℝ) : ℝ := 2 * Real.pi * (1 - crosscapParameter y) / N

private theorem angle_pos {N : ℝ} (hN : 2 ≤ N) (y : ℝ) : 0 < angle N y := by
  unfold angle
  exact div_pos (mul_pos (by positivity) (by linarith [(crosscapParameter_bounds y).2]))
    (by linarith)

private theorem angle_lt_pi {N : ℝ} (hN : 2 ≤ N) (y : ℝ) : angle N y < Real.pi := by
  apply (div_lt_iff₀ (by linarith : 0 < N)).mpr
  calc
    2 * Real.pi * (1 - crosscapParameter y) = Real.pi * (2 * (1 - crosscapParameter y)) := by ring
    _ < Real.pi * N := mul_lt_mul_of_pos_left (by linarith [(crosscapParameter_bounds y).1])
      Real.pi_pos

private def rotatedChord (N : ℝ) (p : unitInterval × ℝ) : ℂ :=
  ⟨Real.cos (angle N p.2), (2 * p.1.val - 1) * Real.sin (angle N p.2)⟩

private theorem rotatedChord_normSq (N : ℝ) (p : unitInterval × ℝ) :
    Complex.normSq (rotatedChord N p) = Real.cos (angle N p.2) ^ 2 +
      (2 * p.1.val - 1) ^ 2 * Real.sin (angle N p.2) ^ 2 := by
  unfold rotatedChord
  rw [Complex.normSq_apply]
  ring

private theorem rotatedChord_norm_le (N : ℝ) (p : unitInterval × ℝ) :
    ‖rotatedChord N p‖ ≤ 1 := by
  have ht : (2 * p.1.val - 1) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg p.1.property.1 (sub_nonneg.mpr p.1.property.2)]
  have h := mul_le_mul_of_nonneg_right ht (sq_nonneg (Real.sin (angle N p.2)))
  have he := Real.sin_sq_add_cos_sq (angle N p.2)
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, rotatedChord_normSq]
  linarith

private theorem rotatedChord_norm_lt {N : ℝ} (hN : 2 ≤ N) (p : unitInterval × ℝ)
    (h₀ : 0 < p.1.val) (h₁ : p.1.val < 1) : ‖rotatedChord N p‖ < 1 := by
  have ht : (2 * p.1.val - 1) ^ 2 < 1 := by nlinarith [mul_pos h₀ (sub_pos.mpr h₁)]
  have hs := Real.sin_pos_of_pos_of_lt_pi (angle_pos hN p.2) (angle_lt_pi hN p.2)
  have h := mul_lt_mul_of_pos_right ht (sq_pos_of_pos hs)
  have he := Real.sin_sq_add_cos_sq (angle N p.2)
  apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, rotatedChord_normSq]
  linarith

private def rotation (N : ℝ) : ℂ := ((1 / N : ℝ).fourierChar : ℂ)

private lemma norm_rotation (N : ℝ) : ‖rotation N‖ = 1 :=
  ((1 / N : ℝ).fourierChar).norm_coe

private theorem rotatedChord_continuous (N : ℝ) : Continuous (rotatedChord N) := by
  let f : unitInterval × ℝ → ℝ × ℝ := fun p =>
    (Real.cos (angle N p.2), (2 * p.1.val - 1) * Real.sin (angle N p.2))
  have hf : Continuous f := by unfold f angle crosscapParameter; fun_prop
  have h := Complex.equivRealProdCLM.symm.continuous.comp hf
  apply h.congr
  intro p
  apply Complex.ext <;>
    simp [f, Complex.equivRealProdCLM_symm_apply, rotatedChord, -Complex.ofReal_cos,
      -Complex.ofReal_sin]

/-- A chord through the disk between the first two crosscap occurrences. -/
def crosscapChord (N : ℝ) : C(unitInterval × ℝ, Complex.ClosedUnitDisc) :=
  ⟨fun p => ⟨rotation N * rotatedChord N p, by
      rw [mem_closedBall_zero_iff, norm_mul, norm_rotation, one_mul]
      exact rotatedChord_norm_le N p⟩,
    Continuous.subtype_mk (continuous_const.mul (rotatedChord_continuous N)) _⟩

lemma crosscapChord_injective {N : ℝ} (hN : 2 ≤ N) : Function.Injective (crosscapChord N) := by
  intro p q he
  have hrot : rotation N ≠ 0 := fun h => by simpa [h] using norm_rotation N
  have hw : rotatedChord N p = rotatedChord N q :=
    mul_left_cancel₀ hrot (congrArg Subtype.val he)
  have hcos := congrArg Complex.re hw
  change Real.cos (angle N p.2) = Real.cos (angle N q.2) at hcos
  have hp : angle N p.2 ∈ Icc (0 : ℝ) Real.pi := ⟨(angle_pos hN _).le, (angle_lt_pi hN _).le⟩
  have hq : angle N q.2 ∈ Icc (0 : ℝ) Real.pi := ⟨(angle_pos hN _).le, (angle_lt_pi hN _).le⟩
  have hAng := Real.strictAntiOn_cos.injOn hp hq hcos
  have hSecond : p.2 = q.2 := by
    unfold angle at hAng
    have hAng' := (div_left_inj' (by linarith : N ≠ 0)).mp hAng
    have hAng'' := mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hAng'
    exact crosscapParameter_injective (sub_right_inj.mp hAng'')
  have hsin : Real.sin (angle N q.2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (angle_pos hN _) (angle_lt_pi hN _)).ne'
  have hIm : (2 * p.1.val - 1) * Real.sin (angle N p.2) =
      (2 * q.1.val - 1) * Real.sin (angle N q.2) := congrArg Complex.im hw
  rw [hSecond] at hIm
  have hx := mul_right_cancel₀ hsin hIm
  exact Prod.ext (Subtype.ext (by linarith)) hSecond

lemma crosscapChord_norm_lt {N : ℝ} (hN : 2 ≤ N) (s : unitInterval) (y : ℝ)
    (h₀ : 0 < s.val) (h₁ : s.val < 1) : ‖(crosscapChord N (s, y)).val‖ < 1 := by
  change ‖rotation N * rotatedChord N (s, y)‖ < 1
  rw [norm_mul, norm_rotation, one_mul]
  exact rotatedChord_norm_lt hN (s, y) h₀ h₁

private lemma rotatedChord_at_one (N y : ℝ) :
    rotatedChord N (1, y) = Complex.exp ((angle N y : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;> norm_num [rotatedChord, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma rotatedChord_at_zero (N y : ℝ) :
    rotatedChord N (0, y) = Complex.exp ((-(angle N y) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;>
    simp [rotatedChord, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma crosscapChord_at_zero (N y : ℝ) :
    crosscapChord N (0, y) = Complex.ClosedUnitDisc.bdyPtOfReal (crosscapParameter y / N) := by
  apply Subtype.ext
  change rotation N * rotatedChord N (0, y) = ((crosscapParameter y / N).fourierChar : ℂ)
  rw [rotatedChord_at_zero, rotation, Real.fourierChar_apply, Real.fourierChar_apply,
    ← Complex.exp_add]
  congr 1
  unfold angle
  push_cast
  ring

lemma crosscapChord_at_one (N y : ℝ) :
    crosscapChord N (1, y) =
      Complex.ClosedUnitDisc.bdyPtOfReal ((1 + crosscapParameter (-y)) / N) := by
  apply Subtype.ext
  change rotation N * rotatedChord N (1, y) = (((1 + crosscapParameter (-y)) / N).fourierChar : ℂ)
  rw [rotatedChord_at_one, rotation, Real.fourierChar_apply, Real.fourierChar_apply,
    ← Complex.exp_add]
  congr 1
  unfold angle
  rw [crosscapParameter_neg]
  push_cast
  ring

end WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate
