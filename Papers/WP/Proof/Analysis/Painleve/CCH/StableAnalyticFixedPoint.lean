/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: boring
-/
import Papers.WP.Proof.Analysis.Painleve.CCH.StableAnalyticIntegral

/-! Genuine holomorphic fixed points on the actual canonical native background. -/

noncomputable section

namespace WP.Analysis.PainleveSectorStable

open Set Filter MeasureTheory Complex Metric
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel
open scoped Topology BoundedContinuousFunction NNReal

lemma stablePicard_exists {s : Side} {R D M : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hM : 0 < M)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (hC : 2 * ‖C‖ ≤ M)
    (hsmall : 2 * D / R + M / (2 * Real.sqrt R) ≤ 1 / 2) :
    ∃ A : StableSpace s R, ‖A‖ ≤ M ∧
      (∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t) ∧
      Tendsto (fun n : ℕ => (stableOperator hR hD hc hp C)^[n] 0) atTop (𝓝 A) := by
  let T := stableOperator hR hD hc hp C
  let S := closedBall (0 : StableSpace s R) M
  have hm : MapsTo T S S := stableOperator_mapsTo_ball hR hD hM hc hp C hC hsmall
  let TS : S → S := hm.restrict T S S
  let : CompleteSpace S := (isClosed_closedBall.isComplete : IsComplete S).completeSpace_coe
  let zeroS : S := ⟨0, by change dist (0 : StableSpace s R) 0 ≤ M; simpa using hM.le⟩
  have hcT : ContractingWith (1 / 2 : ℝ≥0) TS := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro A B
    change dist (T A) (T B) ≤ (1 / 2 : ℝ≥0) *
      dist (A : StableSpace s R) (B : StableSpace s R)
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact stableOperator_half_lipschitz hR hD hM.le hc hp C hsmall A B
      (by have h : dist (A : StableSpace s R) 0 ≤ M := A.property
          simpa only [dist_zero_right] using h)
      (by have h : dist (B : StableSpace s R) 0 ≤ M := B.property
          simpa only [dist_zero_right] using h)
  obtain ⟨A, hfix, hlim, _⟩ := hcT.exists_fixedPoint zeroS (edist_ne_top _ _)
  refine ⟨A, ?_, ?_, ?_⟩
  · have h : dist (A : StableSpace s R) 0 ≤ M := A.property
    simpa only [dist_zero_right] using h
  · intro z
    exact (congrArg (fun A : S => (A : StableSpace s R) z) hfix).symm
  · have hsem : Function.Semiconj (fun A : S => (A : StableSpace s R)) TS T := fun _ => rfl
    have he (n : ℕ) : ((TS^[n] zeroS : S) : StableSpace s R) = T^[n] 0 :=
      hsem.iterate_right n zeroS
    have hh := (continuous_subtype_val.tendsto A).comp hlim
    simpa only [Function.comp_def, he] using hh

lemma stablePicard_analytic {s : Side} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (n : ℕ) :
    AnalyticOnNhd ℂ (stableExtend
      ((stableOperator hR hD
        (hh.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property))
        hp C)^[n] 0)) (stableInterior s R) := by
  induction n with
  | zero =>
    have he : stableExtend (0 : StableSpace s R) = fun _ : ℂ => 0 := by
      funext z
      classical
      simp [stableExtend]
    simpa only [Function.iterate_zero_apply, he] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) (stableInterior s R))
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact stableOperator_analytic hR hD hh hp C _ ih

lemma stableLimit_analytic {s : Side} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (hlim : Tendsto (fun n : ℕ => (stableOperator hR hD
      (hh.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property))
      hp C)^[n] 0) atTop (𝓝 A)) :
    AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R) := by
  have hu := (stableExtend_tendstoUniformlyOn hlim).mono (stableInterior_subset s R)
  have hd := hu.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun n : ℕ =>
      (stablePicard_analytic hR hD hh hp C n).differentiableOn))
    (stableInterior_isOpen s R)
  exact hd.analyticOnNhd (stableInterior_isOpen s R)

/-- No holomorphic field is assumed: analytic Picard iterates converge in the
actual BCF norm to a genuine fixed point on the same canonical background. -/
theorem exists_actual_analytic_stableAmplitude (s : Side) (C : ℂ) :
    ∃ R D : ℝ, 0 < R ∧ 0 ≤ D ∧
      AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R) ∧
      (∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2) ∧
      2 * D / R + (2 * ‖C‖ + 1) / (2 * Real.sqrt R) < 1 / 2 ∧
      ∃ A : StableSpace s R,
        ‖A‖ ≤ 2 * ‖C‖ + 1 ∧
        (∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t) ∧
        AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R) := by
  obtain ⟨C₀, R₀, hC₀, _, hh₀, hdecay⟩ := actualNativeSolution_closed_wedge s
  let D := C₀ + 1
  let M := 2 * ‖C‖ + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨R, hR, hR₀R, hR₁, hsmall⟩ := exists_large_stable_radius D M R₀
  have hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R) :=
    hh₀.mono (stableWedge_mono s hR₀R)
  have hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z) :=
    hh.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property)
  have hp (z : WedgePoint s R) : ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2 :=
    stableLinearPotential_bound hC₀.le (hR₁.trans z.property.2.2)
      (hdecay z (stableWedge_mono s hR₀R z.property))
  have hC : 2 * ‖C‖ ≤ M := by dsimp [M]; linarith
  obtain ⟨A, hA, hfix, hlim⟩ := stablePicard_exists hR hD hM hc hp C hC hsmall.le
  exact ⟨R, D, hR, hD, hh, hp, hsmall, A, hA, hfix,
    stableLimit_analytic hR hD hh hp C A hlim⟩

end WP.Analysis.PainleveSectorStable
