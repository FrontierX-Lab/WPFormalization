/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: boring
-/
import Papers.WP.Proof.Analysis.Painleve.CCH.StableAnalyticFixedPoint
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Bounded horizontal weights, genuine integrable tails and derivative convergence. -/

noncomputable section

namespace WP.Analysis.PainleveSectorStable

open Set Filter MeasureTheory Complex Metric
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel
open scoped Topology BoundedContinuousFunction

def weightedHorizontalIntegral (k : ℝ → ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, k t * F (z + (t : ℂ))

lemma unweightedForcing_bound {s : Side} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) {z : ℂ} (hz : z ∈ stableWedge s R)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖stableForcingExtend A (z + (t : ℂ))‖ ≤ 2 * stableMajorant D ‖A‖ R t := by
  let w := horizontalShift (⟨z, hz⟩ : WedgePoint s R) t
  have ha : ‖A w‖ ≤ ‖A‖ := A.norm_coe_le_norm w
  have hlin := horizontal_potential_majorant hD hR ⟨z, hz⟩ hz.2.2 hp ht
  have hquad := horizontal_quadratic_majorant hR ⟨z, hz⟩ hz.2.2 ht
  have he : z + (t : ℂ) = (w : ℂ) := (horizontalShift_val ⟨z, hz⟩ ht).symm
  rw [he]
  unfold stableForcingExtend
  rw [stableExtend_coe]
  unfold stableNonlinearity
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_pow]
  have hbound := add_le_add
    (mul_le_mul hlin ha (norm_nonneg _) (by positivity))
    (mul_le_mul hquad (pow_le_pow_left₀ (norm_nonneg _) ha 2)
      (sq_nonneg _) (by positivity))
  exact hbound.trans_eq (by unfold stableMajorant; ring)

lemma weightedForcing_integrable {s : Side} {R D K : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) {k : ℝ → ℂ} (hk : Continuous k)
    (hkbound : ∀ t : ℝ, 0 ≤ t → ‖k t‖ ≤ K)
    {z : ℂ} (hz : z ∈ stableWedge s R) :
    IntegrableOn (fun t : ℝ => k t * stableForcingExtend A (z + (t : ℂ))) (Ioi 0) := by
  have hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z) :=
    hh.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property)
  have hs : Continuous (fun t : ℝ => horizontalShift (⟨z, hz⟩ : WedgePoint s R) t) :=
    (continuous_horizontalShift s R).comp (continuous_const.prodMk continuous_id)
  have hw : Continuous (fun t : ℝ => (horizontalShift (⟨z, hz⟩ : WedgePoint s R) t : ℂ)) :=
    continuous_subtype_val.comp hs
  have hslit : ∀ t : ℝ, (horizontalShift (⟨z, hz⟩ : WedgePoint s R) t : ℂ) ∈
      Complex.slitPlane := fun t => stableWedge_slit hR (horizontalShift ⟨z, hz⟩ t).property
  have hnonzero : ∀ t : ℝ, (horizontalShift (⟨z, hz⟩ : WedgePoint s R) t : ℂ) ≠ 0 :=
    fun t => stableWedge_ne_zero hR (horizontalShift ⟨z, hz⟩ t).property
  have hsqrt : Continuous (fun t : ℝ => Complex.sqrt
      (horizontalShift (⟨z, hz⟩ : WedgePoint s R) t : ℂ)) :=
    Complex.differentiableOn_sqrt.continuousOn.comp_continuous hw hslit
  have hsqrt0 (t : ℝ) : Complex.sqrt
      (horizontalShift (⟨z, hz⟩ : WedgePoint s R) t : ℂ) ≠ 0 := by
    intro he
    have hsq : Complex.sqrt (horizontalShift (⟨z, hz⟩ : WedgePoint s R) t : ℂ) ^ 2 =
        (horizontalShift (⟨z, hz⟩ : WedgePoint s R) t : ℂ) :=
      Complex.cpow_nat_inv_pow _ (by norm_num)
    rw [he, zero_pow (by norm_num)] at hsq
    exact hnonzero t hsq.symm
  have hcont : Continuous (fun t : ℝ => k t *
      stableNonlinearity s (horizontalShift (⟨z, hz⟩ : WedgePoint s R) t)
        (A (horizontalShift ⟨z, hz⟩ t))) := by
    unfold stableNonlinearity stableLinearPotential
    exact hk.mul (((hc.comp hs).sub
      (continuous_const.div (continuous_const.mul (hw.pow 2))
        (fun t => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hnonzero t))))).mul
          (A.continuous.comp hs) |>.add
      ((hw.neg.cexp.div (continuous_const.mul hsqrt)
        (fun t => mul_ne_zero (by norm_num) (hsqrt0 t))).mul
          ((A.continuous.comp hs).pow 2)))
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => k t * stableForcingExtend A (z + (t : ℂ)))
      (volume.restrict (Ioi 0)) := by
    apply hcont.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold stableForcingExtend
    rw [← horizontalShift_val (⟨z, hz⟩ : WedgePoint s R) ht.le, stableExtend_coe]
  apply ((integrable_stableMajorant (D := D) (M := ‖A‖) hR).const_mul (2 * K)).mono'
    hmeas
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul]
  have h := mul_le_mul (hkbound t ht.le) (unweightedForcing_bound hR hD hp A hz ht.le)
    (norm_nonneg _) hK
  exact h.trans_eq (by ring)

lemma weightedHorizontalTruncation_tail_bound {s : Side} {R D K : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) {k : ℝ → ℂ} (hk : Continuous k)
    (hkbound : ∀ t : ℝ, 0 ≤ t → ‖k t‖ ≤ K)
    {z : ℂ} (hz : z ∈ stableWedge s R) {T : ℝ} (hT : 0 ≤ T) :
    ‖weightedHorizontalIntegral k (stableForcingExtend A) z -
      horizontalTruncation k (stableForcingExtend A) T z‖ ≤
      ∫ t : ℝ in Ioi T, (2 * K) * stableMajorant D ‖A‖ R t := by
  let f : ℝ → ℂ := fun t => k t * stableForcingExtend A (z + (t : ℂ))
  have hf := weightedForcing_integrable hR hD hK hh hp A hk hkbound hz
  have hfT := hf.mono_set (Ioi_subset_Ioi hT)
  have he := intervalIntegral.integral_interval_add_Ioi hf hfT
  have he' : (∫ t : ℝ in Ioi 0, f t) - ∫ t : ℝ in 0..T, f t =
      ∫ t : ℝ in Ioi T, f t := by rw [← he]; ring
  change ‖(∫ t : ℝ in Ioi 0, f t) - ∫ t : ℝ in 0..T, f t‖ ≤ _
  rw [he']
  have hg : IntegrableOn (fun t : ℝ => (2 * K) * stableMajorant D ‖A‖ R t) (Ioi 0) :=
    (integrable_stableMajorant (D := D) (M := ‖A‖) hR).const_mul (2 * K)
  apply norm_integral_le_of_norm_le (hg.mono_set (Ioi_subset_Ioi hT))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul]
  have h := mul_le_mul (hkbound t (hT.trans ht.le))
    (unweightedForcing_bound hR hD hp A hz (hT.trans ht.le)) (norm_nonneg _) hK
  exact h.trans_eq (by ring)

lemma weightedHorizontalTruncation_tendstoUniformlyOn {s : Side} {R D K : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) {k : ℝ → ℂ} (hk : Continuous k)
    (hkbound : ∀ t : ℝ, 0 ≤ t → ‖k t‖ ≤ K) :
    TendstoUniformlyOn (fun n : ℕ => horizontalTruncation k (stableForcingExtend A) n)
      (weightedHorizontalIntegral k (stableForcingExtend A)) atTop (stableWedge s R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have htail : Tendsto (fun n : ℕ => ∫ t : ℝ in Ioi (n : ℝ),
      (2 * K) * stableMajorant D ‖A‖ R t) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_order.mp htail).2 ε hε] with n hn z hz
  rw [dist_eq_norm]
  exact (weightedHorizontalTruncation_tail_bound hR hD hK hh hp A hk hkbound hz
    (Nat.cast_nonneg n)).trans_lt hn

lemma weightedHorizontalIntegral_analytic {s : Side} {R D K : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    {k : ℝ → ℂ} (hk : Continuous k) (hkbound : ∀ t : ℝ, 0 ≤ t → ‖k t‖ ≤ K) :
    AnalyticOnNhd ℂ (weightedHorizontalIntegral k (stableForcingExtend A))
      (stableInterior s R) := by
  have hF := stableForcingExtend_analytic hR hh A ha
  have hunif := (weightedHorizontalTruncation_tendstoUniformlyOn hR hD hK hh hp
    A hk hkbound).mono (stableInterior_subset s R)
  have hd := hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun n : ℕ =>
      (horizontalTruncation_analytic (stableInterior_isOpen s R)
        (fun _ hz _ ht => stableInterior_horizontal hz ht) hk hF
        (Nat.cast_nonneg n)).differentiableOn)) (stableInterior_isOpen s R)
  exact hd.analyticOnNhd (stableInterior_isOpen s R)

lemma weightedHorizontalTruncation_deriv_tendsto {s : Side} {R D K : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    {k : ℝ → ℂ} (hk : Continuous k) (hkbound : ∀ t : ℝ, 0 ≤ t → ‖k t‖ ≤ K)
    {z : ℂ} (hz : z ∈ stableInterior s R) :
    Tendsto (fun n : ℕ => deriv (horizontalTruncation k (stableForcingExtend A) n) z)
      atTop (𝓝 (deriv (weightedHorizontalIntegral k (stableForcingExtend A)) z)) := by
  have hF := stableForcingExtend_analytic hR hh A ha
  have hunif := (weightedHorizontalTruncation_tendstoUniformlyOn hR hD hK hh hp
    A hk hkbound).mono (stableInterior_subset s R)
  have hder := hunif.tendstoLocallyUniformlyOn.deriv
    (Eventually.of_forall (fun n : ℕ =>
      (horizontalTruncation_analytic (stableInterior_isOpen s R)
        (fun _ hz _ ht => stableInterior_horizontal hz ht) hk hF
        (Nat.cast_nonneg n)).differentiableOn)) (stableInterior_isOpen s R)
  exact hder.tendsto_at hz

end WP.Analysis.PainleveSectorStable
