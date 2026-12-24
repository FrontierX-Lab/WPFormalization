/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: boring
-/
import Papers.WP.Proof.Analysis.Painleve.CCH.StableWedgeInterior

/-! Holomorphic horizontal integrals, obtained by finite truncation and uniform tails. -/

noncomputable section

namespace WP.Analysis.PainleveSectorStable

open Set Filter MeasureTheory Complex Metric
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel
open scoped Topology BoundedContinuousFunction

def horizontalTruncation (k : ℝ → ℂ) (F : ℂ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in 0..T, k t * F (z + (t : ℂ))

lemma horizontalTruncation_rescale (k : ℝ → ℂ) (F : ℂ → ℂ) (T : ℝ) (z : ℂ) :
    horizontalTruncation k F T z =
      (T : ℂ) * ∫ u : ℝ in 0..1, k (T * u) * F (z + ((T * u : ℝ) : ℂ)) := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (fun t : ℝ => k t * F (z + (t : ℂ))) T (a := 0) (b := 1)
  simpa only [mul_zero, mul_one, Complex.real_smul, horizontalTruncation] using h.symm

lemma horizontalTruncation_analytic {U : Set ℂ} (hU : IsOpen U)
    (hshift : ∀ z ∈ U, ∀ t : ℝ, 0 ≤ t → z + (t : ℂ) ∈ U)
    {k : ℝ → ℂ} (hk : Continuous k) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    {T : ℝ} (hT : 0 ≤ T) :
    AnalyticOnNhd ℂ (horizontalTruncation k F T) U := by
  let W : ℂ × ℝ → ℂ := fun p => p.1 + ((T * p.2 : ℝ) : ℂ)
  have hW : Continuous W := by dsimp [W]; fun_prop
  have hWmem : MapsTo W (U ×ˢ Icc (0 : ℝ) 1) U := by
    intro p hp
    exact hshift p.1 hp.1 (T * p.2) (mul_nonneg hT hp.2.1)
  let G : ℂ → ℝ → ℂ := fun z u => k (T * u) * F (z + ((T * u : ℝ) : ℂ))
  let G' : ℂ → ℝ → ℂ := fun z u => k (T * u) * deriv F (z + ((T * u : ℝ) : ℂ))
  have hG : ContinuousOn (fun p : ℂ × ℝ => G p.1 p.2) (U ×ˢ Icc (0 : ℝ) 1) :=
    (hk.comp (by fun_prop)).continuousOn.mul (hF.continuousOn.comp hW.continuousOn hWmem)
  have hG' : ContinuousOn (fun p : ℂ × ℝ => G' p.1 p.2) (U ×ˢ Icc (0 : ℝ) 1) :=
    (hk.comp (by fun_prop)).continuousOn.mul
      (hF.deriv.continuousOn.comp hW.continuousOn hWmem)
  have hd (z : ℂ) (hz : z ∈ U) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun w => G w u) (G' z u) z := by
    have hw := hWmem (x := (z, u)) ⟨hz, hu⟩
    have hf := (hF _ hw).differentiableAt.hasDerivAt.comp z
      ((hasDerivAt_id z).add_const ((T * u : ℝ) : ℂ))
    simpa only [Function.comp_def, id_eq, mul_one, W, G, G'] using hf.const_mul (k (T * u))
  have hi : DifferentiableOn ℂ (fun z => ∫ u : ℝ in 0..1, G z u) U := by
    intro z hz
    have hderiv := hasDerivAt_unitInterval_integral_of_continuousOn hU hG hG' hd hz
    exact hderiv.differentiableAt.differentiableWithinAt
  have he : horizontalTruncation k F T =
      fun z => (T : ℂ) * ∫ u : ℝ in 0..1, G z u := by
    funext z
    exact horizontalTruncation_rescale k F T z
  rw [he]
  exact analyticOnNhd_const.mul (hi.analyticOnNhd hU)

lemma continuous_stableGreenWeight : Continuous (fun t : ℝ => (stableGreenWeight t : ℂ)) := by
  unfold stableGreenWeight
  fun_prop

lemma stableForcing_integrable {s : Side} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) {z : ℂ} (hz : z ∈ stableWedge s R) :
    IntegrableOn (fun t : ℝ => (stableGreenWeight t : ℂ) *
      stableForcingExtend A (z + (t : ℂ))) (Ioi 0) := by
  apply (stableKernel_integrable hR hD hc hp A ⟨z, hz⟩).congr_fun _ measurableSet_Ioi
  intro t ht
  exact stableKernel_eq_forcing A ⟨z, hz⟩ ht.le

lemma stableForcing_bound {s : Side} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) {z : ℂ} (hz : z ∈ stableWedge s R)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(stableGreenWeight t : ℂ) * stableForcingExtend A (z + (t : ℂ))‖ ≤
      stableMajorant D ‖A‖ R t := by
  rw [← stableKernel_eq_forcing A ⟨z, hz⟩ ht]
  exact stableKernel_bound hD hR hp A le_rfl ⟨z, hz⟩ hz.2.2 ht

lemma horizontalTruncation_tail_bound {s : Side} {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) {z : ℂ} (hz : z ∈ stableWedge s R)
    {T : ℝ} (hT : 0 ≤ T) :
    ‖(∫ t : ℝ in Ioi 0, (stableGreenWeight t : ℂ) *
        stableForcingExtend A (z + (t : ℂ))) -
      horizontalTruncation (fun t => (stableGreenWeight t : ℂ))
        (stableForcingExtend A) T z‖ ≤
      ∫ t : ℝ in Ioi T, stableMajorant D ‖A‖ R t := by
  let f : ℝ → ℂ := fun t => (stableGreenWeight t : ℂ) *
    stableForcingExtend A (z + (t : ℂ))
  have hf := stableForcing_integrable hR hD hc hp A hz
  have hfT := hf.mono_set (Ioi_subset_Ioi hT)
  have he := intervalIntegral.integral_interval_add_Ioi hf hfT
  have he' : (∫ t : ℝ in Ioi 0, f t) - ∫ t : ℝ in 0..T, f t =
      ∫ t : ℝ in Ioi T, f t := by rw [← he]; ring
  change ‖(∫ t : ℝ in Ioi 0, f t) - ∫ t : ℝ in 0..T, f t‖ ≤ _
  rw [he']
  apply norm_integral_le_of_norm_le
    ((integrable_stableMajorant (D := D) (M := ‖A‖) hR).mono_set (Ioi_subset_Ioi hT))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact stableForcing_bound hR hD hp A hz (hT.trans ht.le)

lemma stableHorizontalTruncation_tendstoUniformlyOn {s : Side} {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) :
    TendstoUniformlyOn
      (fun n : ℕ => horizontalTruncation (fun t => (stableGreenWeight t : ℂ))
        (stableForcingExtend A) n)
      (fun z : ℂ => ∫ t : ℝ in Ioi 0, (stableGreenWeight t : ℂ) *
        stableForcingExtend A (z + (t : ℂ))) atTop (stableWedge s R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have htail : Tendsto (fun n : ℕ =>
      ∫ t : ℝ in Ioi (n : ℝ), stableMajorant D ‖A‖ R t) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_order.mp htail).2 ε hε] with n hn z hz
  rw [dist_eq_norm]
  exact (horizontalTruncation_tail_bound hR hD hc hp A hz (Nat.cast_nonneg n)).trans_lt hn

lemma stableOperator_analytic {s : Side} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (hA : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R)) :
    AnalyticOnNhd ℂ
      (stableExtend (stableOperator hR hD
        (hh.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property))
        hp C A)) (stableInterior s R) := by
  let hc := hh.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property)
  have hF := stableForcingExtend_analytic hR hh A hA
  have hunif := (stableHorizontalTruncation_tendstoUniformlyOn hR hD hc hp A).mono
    (stableInterior_subset s R)
  have hd := hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun n : ℕ =>
      (horizontalTruncation_analytic (stableInterior_isOpen s R)
        (fun _ hz _ ht => stableInterior_horizontal hz ht)
        continuous_stableGreenWeight hF (Nat.cast_nonneg n)).differentiableOn))
    (stableInterior_isOpen s R)
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => C + ∫ t : ℝ in Ioi 0,
      (stableGreenWeight t : ℂ) * stableForcingExtend A (z + (t : ℂ)))
      (stableInterior s R) :=
    analyticOnNhd_const.add (hd.analyticOnNhd (stableInterior_isOpen s R))
  intro z hz
  apply (ha z hz).congr
  filter_upwards [(stableInterior_isOpen s R).mem_nhds hz] with w hw
  have hq := stableInterior_subset s R hw
  rw [stableExtend_eq_of_mem _ hq, stableOperator_apply]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact (stableKernel_eq_forcing A ⟨w, hq⟩ ht.le).symm

end WP.Analysis.PainleveSectorStable
