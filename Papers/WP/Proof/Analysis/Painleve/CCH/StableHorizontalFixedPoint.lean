/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: boring
-/
import Papers.WP.Proof.Analysis.Painleve.CCH.StableHorizontalOperator

/-! Actual bounded fixed points of the nonlinear horizontal stable equation. -/

noncomputable section

namespace WP.Analysis.PainleveSectorStable

open Set Filter MeasureTheory Metric
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel
open scoped Topology BoundedContinuousFunction NNReal

lemma exists_large_stable_radius (D M R₀ : ℝ) :
    ∃ R : ℝ, 0 < R ∧ R₀ ≤ R ∧ 1 ≤ R ∧
      2 * D / R + M / (2 * Real.sqrt R) < 1 / 2 := by
  have h1 : Tendsto (fun R : ℝ => 2 * D / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun R : ℝ => M / (2 * Real.sqrt R)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := M / 2)).div_atTop Real.tendsto_sqrt_atTop
    convert h using 1
    funext R
    ring
  have hl : Tendsto (fun R : ℝ => 2 * D / R + M / (2 * Real.sqrt R)) atTop (𝓝 0) := by
    simpa using h1.add h2
  have he := hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨R, hsmall, hR₀, hR₁⟩ :=
    (he.and ((eventually_ge_atTop R₀).and (eventually_ge_atTop 1))).exists
  exact ⟨R, lt_of_lt_of_le (by norm_num) hR₁, hR₀, hR₁, hsmall⟩

lemma stableOperator_mapsTo_ball {s : Side} {R D M : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hM : 0 < M)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (hC : 2 * ‖C‖ ≤ M)
    (hsmall : 2 * D / R + M / (2 * Real.sqrt R) ≤ 1 / 2) :
    MapsTo (stableOperator hR hD hc hp C) (closedBall 0 M) (closedBall 0 M) := by
  intro A hA
  have hnorm : ‖A‖ ≤ M := by simpa only [mem_closedBall, dist_zero_right] using hA
  have hbound := stableOperator_norm_le hR hD hM.le hc hp C A hnorm
  have hm := mul_le_mul_of_nonneg_right hsmall hM.le
  have hb : 2 * D * M / R + M ^ 2 / (4 * Real.sqrt R) ≤ M / 2 := by
    have hq : 0 ≤ M ^ 2 / (4 * Real.sqrt R) := by positivity
    have he : (2 * D / R + M / (2 * Real.sqrt R)) * M =
        2 * D * M / R + 2 * (M ^ 2 / (4 * Real.sqrt R)) := by ring
    rw [he] at hm
    linarith
  change dist _ 0 ≤ M
  rw [dist_zero_right]
  linarith

lemma stableOperator_half_lipschitz {s : Side} {R D M : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (hsmall : 2 * D / R + M / (2 * Real.sqrt R) ≤ 1 / 2)
    (A B : StableSpace s R) (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) :
    ‖stableOperator hR hD hc hp C A - stableOperator hR hD hc hp C B‖ ≤
      (1 / 2) * ‖A - B‖ :=
  (stableOperator_sub_norm_le hR hD hM hc hp C A B hA hB).trans
    (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))

/-- On the actual canonical background, every complex amplitude parameter gives
a bounded continuous fixed point of the genuine improper horizontal equation.
This is an integral-family construction, not yet an all-solution classification. -/
theorem exists_actual_stableAmplitude_data (s : Side) (C : ℂ) :
    ∃ R D : ℝ, 0 < R ∧ 0 ≤ D ∧
      Continuous (fun z : WedgePoint s R => actualNativeSolution s z) ∧
      (∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2) ∧
      2 * D / R + (2 * ‖C‖ + 1) / (2 * Real.sqrt R) < 1 / 2 ∧
      ∃ A : StableSpace s R,
      ‖A‖ ≤ 2 * ‖C‖ + 1 ∧
      ∀ z : WedgePoint s R, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t := by
  obtain ⟨C₀, R₀, hC₀, hR₀, hanalytic, hdecay⟩ := actualNativeSolution_closed_wedge s
  let D := C₀ + 1
  let M := 2 * ‖C‖ + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨R, hR, hR₀R, hR₁, hsmall⟩ := exists_large_stable_radius D M R₀
  have hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z) :=
    (hanalytic.mono (stableWedge_mono s hR₀R)).continuousOn.comp_continuous
      continuous_subtype_val (fun z => z.property)
  have hp (z : WedgePoint s R) : ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2 :=
    stableLinearPotential_bound hC₀.le (hR₁.trans z.property.2.2)
      (hdecay z (stableWedge_mono s hR₀R z.property))
  let T := stableOperator hR hD hc hp C
  let S := closedBall (0 : StableSpace s R) M
  have hC : 2 * ‖C‖ ≤ M := by dsimp [M]; linarith
  have hm : MapsTo T S S := stableOperator_mapsTo_ball hR hD hM hc hp C hC hsmall.le
  let TS : S → S := hm.restrict T S S
  let : CompleteSpace S := (isClosed_closedBall.isComplete : IsComplete S).completeSpace_coe
  let zeroS : S := ⟨0, by change dist (0 : StableSpace s R) 0 ≤ M; simpa using hM.le⟩
  have hcT : ContractingWith (1 / 2 : ℝ≥0) TS := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro A B
    change dist (T A) (T B) ≤ (1 / 2 : ℝ≥0) *
      dist (A : StableSpace s R) (B : StableSpace s R)
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact stableOperator_half_lipschitz hR hD hM.le hc hp C hsmall.le A B
      (by have h : dist (A : StableSpace s R) 0 ≤ M := A.property
          simpa only [dist_zero_right] using h)
      (by have h : dist (B : StableSpace s R) 0 ≤ M := B.property
          simpa only [dist_zero_right] using h)
  obtain ⟨A, hfix, _, _⟩ := hcT.exists_fixedPoint zeroS (edist_ne_top _ _)
  refine ⟨R, D, hR, hD, hc, hp, hsmall, A, ?_, ?_⟩
  · have h : dist (A : StableSpace s R) 0 ≤ M := A.property
    simpa only [dist_zero_right] using h
  · intro z
    have hf := congrArg (fun A : S => (A : StableSpace s R) z) hfix
    exact hf.symm

/-- Public construction without exposed auxiliary majorant constants. -/
theorem exists_actual_stableAmplitude (s : Side) (C : ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∃ A : StableSpace s R,
      ‖A‖ ≤ 2 * ‖C‖ + 1 ∧
      ∀ z : WedgePoint s R, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t := by
  obtain ⟨R, _, hR, _, _, _, _, A, hA, hfix⟩ := exists_actual_stableAmplitude_data s C
  exact ⟨R, hR, A, hA, hfix⟩

lemma stableFixedPoint_unique {s : Side} {R D M : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (hsmall : 2 * D / R + M / (2 * Real.sqrt R) ≤ 1 / 2)
    (A B : StableSpace s R) (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M)
    (hfixA : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t)
    (hfixB : ∀ z, B z = C + ∫ t : ℝ in Ioi 0, stableKernel B z t) : A = B := by
  have hTA : stableOperator hR hD hc hp C A = A := by
    ext z
    exact (hfixA z).symm
  have hTB : stableOperator hR hD hc hp C B = B := by
    ext z
    exact (hfixB z).symm
  have h := stableOperator_half_lipschitz hR hD hM hc hp C hsmall A B hA hB
  rw [hTA, hTB] at h
  have he : ‖A - B‖ = 0 := by nlinarith [norm_nonneg (A - B)]
  exact sub_eq_zero.mp (norm_eq_zero.mp he)

end WP.Analysis.PainleveSectorStable
