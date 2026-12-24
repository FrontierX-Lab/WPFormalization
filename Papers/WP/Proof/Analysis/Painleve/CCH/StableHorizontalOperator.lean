/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: boring
-/
import Papers.WP.Proof.Analysis.Painleve.CCH.StableHorizontalBounds
import Mathlib.Analysis.Complex.SqrtDeriv

/-! The actual horizontal nonlinear stable-amplitude operator. -/

noncomputable section

namespace WP.Analysis.PainleveSectorStable

open Set Filter MeasureTheory Complex
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel
open scoped Topology BoundedContinuousFunction

abbrev WedgePoint (s : Side) (R : ℝ) := ↥(stableWedge s R)
abbrev StableSpace (s : Side) (R : ℝ) := WedgePoint s R →ᵇ ℂ

/-- A globally continuous real parametrization; only positive times are integrated. -/
def horizontalShift {s : Side} {R : ℝ} (z : WedgePoint s R) (t : ℝ) :
    WedgePoint s R :=
  ⟨(z : ℂ) + ((max t 0 : ℝ) : ℂ), stableWedge_horizontal z.property (le_max_right _ _)⟩

lemma horizontalShift_val {s : Side} {R : ℝ} (z : WedgePoint s R)
    {t : ℝ} (ht : 0 ≤ t) :
    (horizontalShift z t : ℂ) = (z : ℂ) + (t : ℂ) := by
  simp only [horizontalShift, max_eq_left ht]

lemma continuous_horizontalShift (s : Side) (R : ℝ) :
    Continuous (fun p : WedgePoint s R × ℝ => horizontalShift p.1 p.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).add
    (Complex.continuous_ofReal.comp (continuous_snd.max continuous_const))

/-- The true coefficient after multiplying a difference by the principal square root. -/
def stableLinearPotential (s : Side) (z : ℂ) : ℂ :=
  actualNativeSolution s z - 1 / (4 * z ^ 2)

/-- The exact quadratic amplitude forcing, retaining the canonical actual solution. -/
def stableNonlinearity (s : Side) (z a : ℂ) : ℂ :=
  stableLinearPotential s z * a + Complex.exp (-z) / (2 * Complex.sqrt z) * a ^ 2

lemma stableLinearPotential_bound {s : Side} {C : ℝ} (hC : 0 ≤ C)
    {z : ℂ} (hz : 1 ≤ ‖z‖)
    (hh : ‖actualNativeSolution s z‖ ≤ C * Real.rpow ‖z‖ (-4)) :
    ‖stableLinearPotential s z‖ ≤ (C + 1) / ‖z‖ ^ 2 := by
  have hn : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz
  have hp : ‖z‖ ^ 2 ≤ ‖z‖ ^ 4 := by nlinarith [sq_nonneg (‖z‖ ^ 2 - 1)]
  have hh' : ‖actualNativeSolution s z‖ ≤ C / ‖z‖ ^ 2 := by
    have he : Real.rpow ‖z‖ (-4) = (‖z‖ ^ 4)⁻¹ := by
      exact Real.rpow_neg_natCast ‖z‖ 4
    rw [he, ← div_eq_mul_inv] at hh
    exact hh.trans (div_le_div_of_nonneg_left hC (pow_pos hn _) hp)
  have hi : ‖(1 : ℂ) / (4 * z ^ 2)‖ ≤ 1 / ‖z‖ ^ 2 := by
    simp only [norm_div, norm_one, norm_mul, norm_pow]
    norm_num
    nlinarith [inv_nonneg.mpr (sq_nonneg ‖z‖)]
  exact (norm_sub_le _ _).trans ((add_le_add hh' hi).trans_eq (by ring))

lemma stableNonlinearity_bound {s : Side} {D M : ℝ} {z a : ℂ}
    (hp : ‖stableLinearPotential s z‖ ≤ D / ‖z‖ ^ 2) (ha : ‖a‖ ≤ M) :
    ‖stableNonlinearity s z a‖ ≤
      D / ‖z‖ ^ 2 * M + Real.exp (-z.re) / (2 * Real.sqrt ‖z‖) * M ^ 2 := by
  unfold stableNonlinearity
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_pow, norm_div, Complex.norm_exp, Complex.neg_re,
    norm_mul, complex_norm_sqrt]
  norm_num
  apply add_le_add
  · exact mul_le_mul hp ha (norm_nonneg _) ((norm_nonneg _).trans hp)
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ha 2) (by positivity)

lemma stableNonlinearity_sub_bound {s : Side} {D M : ℝ}
    {z a b : ℂ} (hp : ‖stableLinearPotential s z‖ ≤ D / ‖z‖ ^ 2)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ‖stableNonlinearity s z a - stableNonlinearity s z b‖ ≤
      (D / ‖z‖ ^ 2 + Real.exp (-z.re) / Real.sqrt ‖z‖ * M) * ‖a - b‖ := by
  have he : stableNonlinearity s z a - stableNonlinearity s z b =
      (stableLinearPotential s z + Complex.exp (-z) / (2 * Complex.sqrt z) * (a + b)) *
        (a - b) := by unfold stableNonlinearity; ring
  rw [he, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  have hs : ‖a + b‖ ≤ 2 * M := (norm_add_le _ _).trans (by linarith)
  rw [norm_mul, norm_div, Complex.norm_exp, Complex.neg_re,
    norm_mul, complex_norm_sqrt]
  norm_num
  have hq : 0 ≤ Real.exp (-z.re) / (2 * Real.sqrt ‖z‖) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hs hq
  apply add_le_add hp
  convert hmul using 1
  ring

/-- The exact positive Green weight for the boundary condition at horizontal infinity. -/
def stableGreenWeight (t : ℝ) : ℝ := (1 - Real.exp (-2 * t)) / 2

def stableKernel {s : Side} {R : ℝ} (A : StableSpace s R)
    (z : WedgePoint s R) (t : ℝ) : ℂ :=
  (stableGreenWeight t : ℂ) * stableNonlinearity s (horizontalShift z t) (A (horizontalShift z t))

def stableMajorant (D M ρ t : ℝ) : ℝ :=
  2 * D * M / (ρ + t) ^ 2 + M ^ 2 / (4 * Real.sqrt ρ) * Real.exp (-t)

lemma integrable_stableMajorant {D M ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (stableMajorant D M ρ) (Ioi 0) := by
  have h := ((integrable_horizontal_inv_square hρ).const_mul (2 * D * M)).add
    (integrable_horizontal_exp.const_mul (M ^ 2 / (4 * Real.sqrt ρ)))
  have he : stableMajorant D M ρ =
      (fun t => 2 * D * M * (1 / (ρ + t) ^ 2)) +
        (fun t => M ^ 2 / (4 * Real.sqrt ρ) * Real.exp (-t)) := by
    funext t
    simp only [Pi.add_apply, stableMajorant]
    ring
  rw [he]
  exact h

lemma integral_stableMajorant {D M ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t : ℝ in Ioi 0, stableMajorant D M ρ t =
      2 * D * M / ρ + M ^ 2 / (4 * Real.sqrt ρ) := by
  have he : stableMajorant D M ρ = fun t =>
      (2 * D * M) * (1 / (ρ + t) ^ 2) +
        (M ^ 2 / (4 * Real.sqrt ρ)) * Real.exp (-t) := by funext t; unfold stableMajorant; ring
  rw [he, integral_add ((integrable_horizontal_inv_square hρ).const_mul _)
    (integrable_horizontal_exp.const_mul _), integral_const_mul, integral_const_mul,
    integral_horizontal_inv_square hρ, integral_horizontal_exp]
  ring

lemma horizontal_potential_majorant {s : Side} {R D ρ : ℝ}
    (hD : 0 ≤ D) (hρ : 0 < ρ) (z : WedgePoint s R) (hρz : ρ ≤ ‖(z : ℂ)‖)
    (hp : ∀ w : WedgePoint s R, ‖stableLinearPotential s w‖ ≤ D / ‖(w : ℂ)‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖stableLinearPotential s (horizontalShift z t)‖ ≤ 4 * D / (ρ + t) ^ 2 := by
  have hn : 0 < ‖(z : ℂ)‖ := hρ.trans_le hρz
  have hw := norm_le_horizontal_add z.property.1 ht
  have hh := horizontal_norm_sum z.property.1 ht
  have hinv : 1 / ‖(z : ℂ) + (t : ℂ)‖ ^ 2 ≤ 4 / (ρ + t) ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos (hn.trans_le hw))
      (sq_pos_of_pos (by positivity : 0 < ρ + t))).mpr
    nlinarith
  have hb := mul_le_mul_of_nonneg_left hinv hD
  have hpot := hp (horizontalShift z t)
  rw [horizontalShift_val z ht] at hpot ⊢
  exact hpot.trans (by convert hb using 1 <;> ring)

lemma horizontal_quadratic_majorant {s : Side} {R ρ : ℝ}
    (hρ : 0 < ρ) (z : WedgePoint s R) (hρz : ρ ≤ ‖(z : ℂ)‖)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-(horizontalShift z t : ℂ)) /
      (2 * Complex.sqrt (horizontalShift z t : ℂ))‖ ≤
      Real.exp (-t) / (2 * Real.sqrt ρ) := by
  rw [horizontalShift_val z ht]
  have hs := horizontal_inv_sqrt hρ z.property.1 hρz ht
  have he := horizontal_exp_bound z.property.1 t
  have hh := mul_le_mul he hs (norm_nonneg _) (Real.exp_pos (-t)).le
  rw [norm_inv] at hh
  simp only [norm_div, norm_mul, norm_inv] at hs ⊢
  norm_num
  convert mul_le_mul_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1 <;>
    simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

lemma stableKernel_bound {s : Side} {R D M ρ : ℝ}
    (hD : 0 ≤ D) (hρ : 0 < ρ)
    (hp : ∀ w : WedgePoint s R, ‖stableLinearPotential s w‖ ≤ D / ‖(w : ℂ)‖ ^ 2)
    (A : StableSpace s R) (hA : ‖A‖ ≤ M) (z : WedgePoint s R)
    (hρz : ρ ≤ ‖(z : ℂ)‖) {t : ℝ} (ht : 0 ≤ t) :
    ‖stableKernel A z t‖ ≤ stableMajorant D M ρ t := by
  let w := horizontalShift z t
  have ha : ‖A w‖ ≤ M := (A.norm_coe_le_norm w).trans hA
  have hlin := horizontal_potential_majorant hD hρ z hρz hp ht
  have hquad := horizontal_quadratic_majorant hρ z hρz ht
  have hk : 0 ≤ stableGreenWeight t := greenKernel_nonneg ht
  have hk' : stableGreenWeight t ≤ 1 / 2 := greenKernel_le_half t
  unfold stableKernel
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]
  have hnorm : ‖stableNonlinearity s w (A w)‖ ≤
      4 * D / (ρ + t) ^ 2 * M + Real.exp (-t) / (2 * Real.sqrt ρ) * M ^ 2 := by
    unfold stableNonlinearity
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_pow]
    exact add_le_add (mul_le_mul hlin ha (norm_nonneg _) (by positivity))
      (mul_le_mul hquad (pow_le_pow_left₀ (norm_nonneg _) ha 2)
        (sq_nonneg _) (by positivity))
  exact (mul_le_mul hk' hnorm (norm_nonneg _) (by positivity)).trans_eq (by
    unfold stableMajorant
    ring)

lemma continuous_stableKernel {s : Side} {R : ℝ} (hR : 0 < R)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (A : StableSpace s R) :
    Continuous (fun p : WedgePoint s R × ℝ => stableKernel A p.1 p.2) := by
  have hs := continuous_horizontalShift s R
  have hw : Continuous (fun p : WedgePoint s R × ℝ => (horizontalShift p.1 p.2 : ℂ)) :=
    continuous_subtype_val.comp hs
  have hzero (p : WedgePoint s R × ℝ) : (horizontalShift p.1 p.2 : ℂ) ≠ 0 :=
    stableWedge_ne_zero hR (horizontalShift p.1 p.2).property
  have hsqrt : Continuous (fun z : WedgePoint s R => Complex.sqrt (z : ℂ)) :=
    Complex.differentiableOn_sqrt.continuousOn.comp_continuous continuous_subtype_val
      (fun z => stableWedge_slit hR z.property)
  have hsqrt0 (p : WedgePoint s R × ℝ) :
      Complex.sqrt (horizontalShift p.1 p.2 : ℂ) ≠ 0 := by
    intro he
    have hsq : Complex.sqrt (horizontalShift p.1 p.2 : ℂ) ^ 2 =
        (horizontalShift p.1 p.2 : ℂ) := Complex.cpow_nat_inv_pow _ (by norm_num)
    rw [he, zero_pow (by norm_num)] at hsq
    exact hzero p hsq.symm
  have hlin : Continuous (fun p : WedgePoint s R × ℝ =>
      stableLinearPotential s (horizontalShift p.1 p.2)) :=
    (hc.comp hs).sub (continuous_const.div (continuous_const.mul (hw.pow 2))
      (fun p => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hzero p))))
  have hquad : Continuous (fun p : WedgePoint s R × ℝ =>
      Complex.exp (-(horizontalShift p.1 p.2 : ℂ)) /
        (2 * Complex.sqrt (horizontalShift p.1 p.2 : ℂ))) :=
    hw.neg.cexp.div (continuous_const.mul (hsqrt.comp hs))
      (fun p => mul_ne_zero (by norm_num) (hsqrt0 p))
  have hA := A.continuous.comp hs
  have hk : Continuous (fun p : WedgePoint s R × ℝ => (stableGreenWeight p.2 : ℂ)) := by
    unfold stableGreenWeight
    fun_prop
  exact hk.mul ((hlin.mul hA).add (hquad.mul (hA.pow 2)))

lemma stableKernel_integrable {s : Side} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) (z : WedgePoint s R) :
    IntegrableOn (stableKernel A z) (Ioi 0) := by
  have hcont : Continuous (stableKernel A z) := (continuous_stableKernel hR hc A).comp
    (continuous_const.prodMk continuous_id)
  apply (integrable_stableMajorant (D := D) (M := ‖A‖) hR).mono'
    hcont.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact stableKernel_bound hD hR hp A le_rfl z z.property.2.2 ht.le

lemma continuous_stableIntegral {s : Side} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) :
    Continuous (fun z : WedgePoint s R => ∫ t : ℝ in Ioi 0, stableKernel A z t) := by
  apply continuous_of_dominated
    (bound := stableMajorant D ‖A‖ R)
  · intro z
    exact ((continuous_stableKernel hR hc A).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro z
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact stableKernel_bound hD hR hp A le_rfl z z.property.2.2 ht.le
  · exact integrable_stableMajorant hR
  · exact Filter.Eventually.of_forall (fun t =>
      (continuous_stableKernel hR hc A).comp (continuous_id.prodMk continuous_const))

lemma norm_stableIntegral_le {s : Side} {R D ρ : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) (z : WedgePoint s R) (hρ : 0 < ρ) (hρz : ρ ≤ ‖(z : ℂ)‖) :
    ‖∫ t : ℝ in Ioi 0, stableKernel A z t‖ ≤
      2 * D * ‖A‖ / ρ + ‖A‖ ^ 2 / (4 * Real.sqrt ρ) := by
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_stableMajorant hρ]
  apply integral_mono_ae (stableKernel_integrable hR hD hc hp A z).norm
    (integrable_stableMajorant hρ)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact stableKernel_bound hD hρ hp A le_rfl z hρz ht.le

/-- A bounded continuous self-map defined by the actual improper horizontal integral. -/
def stableOperator {s : Side} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R) : StableSpace s R :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => C + ∫ t : ℝ in Ioi 0, stableKernel A z t)
    (continuous_const.add (continuous_stableIntegral hR hD hc hp A))
    (‖C‖ + 2 * D * ‖A‖ / R + ‖A‖ ^ 2 / (4 * Real.sqrt R))
    (fun z => (norm_add_le _ _).trans (by
      have h := norm_stableIntegral_le hR hD hc hp A z hR z.property.2.2
      linarith))

lemma stableOperator_apply {s : Side} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R) (z : WedgePoint s R) :
    stableOperator hR hD hc hp C A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t := rfl

def stableLipschitzMajorant (D M ρ t : ℝ) : ℝ :=
  2 * D / (ρ + t) ^ 2 + M / (2 * Real.sqrt ρ) * Real.exp (-t)

lemma integrable_stableLipschitzMajorant {D M ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (stableLipschitzMajorant D M ρ) (Ioi 0) := by
  have h := ((integrable_horizontal_inv_square hρ).const_mul (2 * D)).add
    (integrable_horizontal_exp.const_mul (M / (2 * Real.sqrt ρ)))
  have he : stableLipschitzMajorant D M ρ =
      (fun t => 2 * D * (1 / (ρ + t) ^ 2)) +
        (fun t => M / (2 * Real.sqrt ρ) * Real.exp (-t)) := by
    funext t
    simp only [Pi.add_apply, stableLipschitzMajorant]
    ring
  rw [he]
  exact h

lemma integral_stableLipschitzMajorant {D M ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t : ℝ in Ioi 0, stableLipschitzMajorant D M ρ t =
      2 * D / ρ + M / (2 * Real.sqrt ρ) := by
  have he : stableLipschitzMajorant D M ρ = fun t =>
      (2 * D) * (1 / (ρ + t) ^ 2) +
        (M / (2 * Real.sqrt ρ)) * Real.exp (-t) := by
    funext t
    unfold stableLipschitzMajorant
    ring
  rw [he, integral_add ((integrable_horizontal_inv_square hρ).const_mul _)
    (integrable_horizontal_exp.const_mul _), integral_const_mul, integral_const_mul,
    integral_horizontal_inv_square hρ, integral_horizontal_exp]
  ring

lemma stableKernel_sub_bound {s : Side} {R D M : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hR : 0 < R)
    (hp : ∀ w : WedgePoint s R, ‖stableLinearPotential s w‖ ≤ D / ‖(w : ℂ)‖ ^ 2)
    (A B : StableSpace s R) (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M)
    (z : WedgePoint s R) {t : ℝ} (ht : 0 ≤ t) :
    ‖stableKernel A z t - stableKernel B z t‖ ≤
      stableLipschitzMajorant D M R t * ‖A - B‖ := by
  let w := horizontalShift z t
  have ha : ‖A w‖ ≤ M := (A.norm_coe_le_norm w).trans hA
  have hb : ‖B w‖ ≤ M := (B.norm_coe_le_norm w).trans hB
  have hsum : ‖A w + B w‖ ≤ 2 * M := (norm_add_le _ _).trans (by linarith)
  have hd : ‖A w - B w‖ ≤ ‖A - B‖ := (A - B).norm_coe_le_norm w
  have hlin := horizontal_potential_majorant hD hR z z.property.2.2 hp ht
  have hquad := horizontal_quadratic_majorant hR z z.property.2.2 ht
  have he : stableKernel A z t - stableKernel B z t =
      (stableGreenWeight t : ℂ) *
        ((stableLinearPotential s w + Complex.exp (-(w : ℂ)) /
          (2 * Complex.sqrt (w : ℂ)) * (A w + B w)) * (A w - B w)) := by
    unfold stableKernel stableNonlinearity
    dsimp only [w]
    ring
  have hcoef : ‖stableLinearPotential s w + Complex.exp (-(w : ℂ)) /
      (2 * Complex.sqrt (w : ℂ)) * (A w + B w)‖ ≤
      4 * D / (R + t) ^ 2 + Real.exp (-t) / (Real.sqrt R) * M := by
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have hmul := mul_le_mul hquad hsum (norm_nonneg _) (by positivity)
    exact add_le_add hlin (hmul.trans_eq (by ring))
  have hk : 0 ≤ stableGreenWeight t := greenKernel_nonneg ht
  rw [he, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]
  have hcoeff := mul_le_mul (greenKernel_le_half t) hcoef (norm_nonneg _) (by positivity)
  have hd' := mul_le_mul hcoeff hd (norm_nonneg _) (by positivity)
  convert hd' using 1 <;> simp only [stableLipschitzMajorant, stableGreenWeight] <;> ring

lemma stableOperator_sub_norm_le {s : Side} {R D M : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A B : StableSpace s R) (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) :
    ‖stableOperator hR hD hc hp C A - stableOperator hR hD hc hp C B‖ ≤
      (2 * D / R + M / (2 * Real.sqrt R)) * ‖A - B‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro z
  change ‖stableOperator hR hD hc hp C A z - stableOperator hR hD hc hp C B z‖ ≤ _
  rw [stableOperator_apply, stableOperator_apply, add_sub_add_left_eq_sub,
    ← integral_sub (stableKernel_integrable hR hD hc hp A z)
      (stableKernel_integrable hR hD hc hp B z)]
  apply (norm_integral_le_integral_norm _).trans
  have hi := (integrable_stableLipschitzMajorant (D := D) (M := M) hR).mul_const ‖A - B‖
  have he : (∫ t : ℝ in Ioi 0, stableLipschitzMajorant D M R t * ‖A - B‖) =
      (2 * D / R + M / (2 * Real.sqrt R)) * ‖A - B‖ := by
    rw [integral_mul_const, integral_stableLipschitzMajorant hR]
  rw [← he]
  apply integral_mono_ae
    ((stableKernel_integrable hR hD hc hp A z).sub
      (stableKernel_integrable hR hD hc hp B z)).norm hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact stableKernel_sub_bound hD hM hR hp A B hA hB z ht.le

lemma stableOperator_norm_le {s : Side} {R D M : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R) (hA : ‖A‖ ≤ M) :
    ‖stableOperator hR hD hc hp C A‖ ≤
      ‖C‖ + 2 * D * M / R + M ^ 2 / (4 * Real.sqrt R) := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro z
  rw [stableOperator_apply]
  apply (norm_add_le _ _).trans
  have h := norm_stableIntegral_le hR hD hc hp A z hR z.property.2.2
  have hb : 2 * D * ‖A‖ / R + ‖A‖ ^ 2 / (4 * Real.sqrt R) ≤
      2 * D * M / R + M ^ 2 / (4 * Real.sqrt R) := by gcongr
  linarith

end WP.Analysis.PainleveSectorStable
