/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: boring
-/
import Papers.WP.Proof.Analysis.Painleve.ActualNativeGlobal
import Papers.WP.Proof.Analysis.Painleve.NativeLaplaceWatsonCone
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Actual closed horizontal wedges used by the scalar stable-amplitude equation. -/

noncomputable section

namespace WP.Analysis.PainleveSectorStable

open Set Complex
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel

/-- The actual selected-side wedge, including the selected imaginary ray. -/
def stableWedge (s : Side) (R : ℝ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ -z.re ≤ sideSign s * z.im ∧ R ≤ ‖z‖}

lemma sideSign_sq (s : Side) : sideSign s ^ 2 = 1 := by
  cases s <;> norm_num [sideSign]

lemma sideSign_abs (s : Side) : |sideSign s| = 1 := by
  cases s <;> norm_num [sideSign]

lemma stableWedge_isClosed (s : Side) (R : ℝ) : IsClosed (stableWedge s R) :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re.neg
      (continuous_const.mul Complex.continuous_im)).inter
        (isClosed_le continuous_const continuous_norm))

lemma norm_le_horizontal_add {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖z‖ ≤ ‖z + (t : ℂ)‖ := by
  have hn := Complex.normSq_add z (t : ℂ)
  have hs : ‖z‖ ^ 2 ≤ ‖z + (t : ℂ)‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, add_zero]
    nlinarith
  nlinarith [norm_nonneg z, norm_nonneg (z + (t : ℂ))]

lemma stableWedge_horizontal {s : Side} {R : ℝ} {z : ℂ}
    (hz : z ∈ stableWedge s R) {t : ℝ} (ht : 0 ≤ t) :
    z + (t : ℂ) ∈ stableWedge s R := by
  rcases hz with ⟨hre, him, hr⟩
  refine ⟨?_, ?_, hr.trans (norm_le_horizontal_add hre ht)⟩
  · simpa only [Complex.add_re, Complex.ofReal_re] using add_nonneg hre ht
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero]
    linarith

lemma stableWedge_ne_zero {s : Side} {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ stableWedge s R) : z ≠ 0 := by
  intro he
  have hr := hz.2.2
  simpa [he] using hR.trans_le hr

lemma stableWedge_slit {s : Side} {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ stableWedge s R) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : z.im = 0
  · left
    have hre : z.re ≠ 0 := by
      intro he
      exact stableWedge_ne_zero hR hz (Complex.ext he hi)
    exact lt_of_le_of_ne hz.1 (Ne.symm hre)
  · exact Or.inr hi

/-- A fixed genuine Borel ray whose convergence cone contains the entire wedge. -/
def stableBorelDirection (s : Side) : ℂ :=
  ((2 : ℂ) - (sideSign s : ℂ) * Complex.I) / (Real.sqrt 5 : ℂ)

lemma stableBorelDirection_re (s : Side) :
    (stableBorelDirection s).re = 2 / Real.sqrt 5 := by
  simp [stableBorelDirection, Complex.div_ofReal_re]

lemma stableBorelDirection_im (s : Side) :
    (stableBorelDirection s).im = -sideSign s / Real.sqrt 5 := by
  simp [stableBorelDirection, Complex.div_ofReal_im]

lemma stableBorelDirection_norm (s : Side) : ‖stableBorelDirection s‖ = 1 := by
  have h5 : 0 < Real.sqrt 5 := by positivity
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn : ‖stableBorelDirection s‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, stableBorelDirection_re,
      stableBorelDirection_im]
    field_simp
    nlinarith [sideSign_sq s]
  nlinarith [norm_nonneg (stableBorelDirection s)]

lemma stableBorelDirection_signed (s : Side) :
    0 < (-sideSign s) * (stableBorelDirection s).im := by
  rw [stableBorelDirection_im]
  have hs := sideSign_sq s
  have h5 : 0 < Real.sqrt 5 := by positivity
  field_simp
  nlinarith

lemma stableBorelDirection_im_ne_zero (s : Side) :
    (stableBorelDirection s).im ≠ 0 := by
  intro he
  have hp := stableBorelDirection_signed s
  rw [he, mul_zero] at hp
  exact (lt_irrefl 0) hp

lemma stableWedge_linear_norm {s : Side} {R : ℝ} {z : ℂ}
    (hz : z ∈ stableWedge s R) :
    ‖z‖ ≤ 2 * (2 * z.re + sideSign s * z.im) := by
  have habs : |z.im| = |sideSign s * z.im| := by
    rw [abs_mul, sideSign_abs, one_mul]
  have hb : |sideSign s * z.im| ≤ 2 * z.re + sideSign s * z.im := by
    rw [abs_le]
    constructor <;> linarith [hz.1, hz.2.1]
  have hn := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg hz.1, habs] at hn
  linarith [hz.2.1]

lemma stableWedge_convergence_cone {s : Side} {R : ℝ} {z : ℂ}
    (hz : z ∈ stableWedge s R) :
    (1 / (2 * Real.sqrt 5)) * ‖z‖ ≤ (z * stableBorelDirection s).re := by
  rw [Complex.mul_re, stableBorelDirection_re, stableBorelDirection_im]
  have h5 : 0 < Real.sqrt 5 := by positivity
  have hn := stableWedge_linear_norm hz
  apply (mul_le_mul_iff_right₀ h5).mp
  field_simp
  nlinarith

end WP.Analysis.PainleveSectorStable
