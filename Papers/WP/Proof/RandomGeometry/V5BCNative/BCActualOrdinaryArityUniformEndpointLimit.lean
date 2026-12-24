import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityExcursionLimit
import Mathlib.Topology.Sequences

/-! Uniform weak tests at the actual jointly conditioned lattice endpoints
in a compact range of the centered and scaled number of red leaves. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Path := C(Icc (0 : ℝ) 1, ℝ)

private theorem inverseSqrtLength_tendsto :
    Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private def centeredRedEndpoint (d : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * actualBCMarkedRedMean + d * Real.sqrt (n : ℝ)

private theorem scaledEndpoint_rounded_tendsto (d : ℝ) :
    Tendsto (fun n : ℕ => actualMarkedBridgeScaledEndpoint n (-1, ⌊centeredRedEndpoint d n⌋))
      atTop (𝓝 (0, d)) := by
  let H (n : ℕ) := (Real.sqrt (n : ℝ))⁻¹
  have hH : Tendsto H atTop (𝓝 0) := inverseSqrtLength_tendsto
  have hFirst : Tendsto (fun n => H n * (-1 : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hH.mul_const (-1 : ℝ)
  have hSmall := squeeze_zero (fun n => mul_nonneg (by dsimp [H]; positivity) (Int.fract_nonneg _))
    (fun n => mul_le_of_le_one_right (by dsimp [H]; positivity)
      (Int.fract_lt_one (centeredRedEndpoint d n)).le) hH
  have hEq :
      (fun n : ℕ => H n * ((⌊centeredRedEndpoint d n⌋ : ℤ) -
        (n : ℝ) * actualBCMarkedRedMean)) =ᶠ[atTop]
          fun n => d - H n * Int.fract (centeredRedEndpoint d n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'
    have hRounded : ((⌊centeredRedEndpoint d n⌋ : ℤ) : ℝ) -
        (n : ℝ) * actualBCMarkedRedMean =
        d * Real.sqrt (n : ℝ) - Int.fract (centeredRedEndpoint d n) := by
      rw [Int.fract]
      unfold centeredRedEndpoint
      ring
    rw [hRounded, mul_sub]
    have hMul : H n * (d * Real.sqrt (n : ℝ)) = d := by
      calc
        _ = ((Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ)) * d := by dsimp [H]; ring
        _ = d := by rw [inv_mul_cancel₀ hs, one_mul]
    rw [hMul]
  have hSecond := ((tendsto_const_nhds (x := d)).sub hSmall).congr' hEq.symm
  simpa only [actualMarkedBridgeScaledEndpoint, Prod.smul_mk, smul_eq_mul, Int.cast_neg,
    Int.cast_one, sub_zero, H] using hFirst.prodMk_nhds hSecond

private theorem scaledEndpoint_first_tendsto (z : ℕ → ℤ) :
    Tendsto (fun n => (actualMarkedBridgeScaledEndpoint n (-1, z n)).1) atTop (𝓝 0) := by
  simpa only [actualMarkedBridgeScaledEndpoint, Prod.smul_mk, smul_eq_mul, Int.cast_neg,
    Int.cast_one, zero_mul] using inverseSqrtLength_tendsto.mul_const (-1 : ℝ)

/-- For ordinary marked words, convergence of every bounded continuous arity
test is uniform over compact ranges of the true scaled red-leaf residual. -/
theorem actualMarkedBridgeCycleArity_radial_test_uniform
    (p : ProbabilityMeasure Path) (f : Path →ᵇ ℝ) (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ l : ℤ, |(actualMarkedBridgeScaledEndpoint n (-1, l)).2| ≤ B →
      |(∫ x, f x ∂(actualMarkedBridgeCycleArityProbability p n (-1, l) : Measure Path)) -
        ∫ x, f x ∂(actualArityRadialExcursionProbability : Measure Path)| < ε := by
  classical
  let L := ∫ x, f x ∂(actualArityRadialExcursionProbability : Measure Path)
  let E (n : ℕ) (l : ℤ) :=
    ∫ x, f x ∂(actualMarkedBridgeCycleArityProbability p n (-1, l) : Measure Path)
  let Z (n : ℕ) (l : ℤ) := actualMarkedBridgeScaledEndpoint n (-1, l)
  change ∀ᶠ n in atTop, ∀ l : ℤ, |(Z n l).2| ≤ B → |E n l - L| < ε
  by_contra h
  have hFreq : ∃ᶠ n in atTop, ∃ l : ℤ, |(Z n l).2| ≤ B ∧ ε ≤ |E n l - L| := by
    simpa only [Filter.Frequently, not_exists, not_and, not_le] using h
  obtain ⟨φ, hφ, hBad⟩ := extraction_of_frequently_atTop hFreq
  choose z hBound hError using hBad
  let Y (k : ℕ) := (Z (φ k) (z k)).2
  obtain ⟨a, _, ψ, hψ, hY⟩ := isCompact_Icc.tendsto_subseq
    (x := Y) (s := Icc (-B) B) (fun k => abs_le.mp (hBound k))
  let K := φ ∘ ψ
  have hK : StrictMono K := hφ.comp hψ
  let l (n : ℕ) : ℤ :=
    if H : ∃ k, K k = n then z (ψ H.choose) else ⌊centeredRedEndpoint a n⌋
  have hAt (k : ℕ) : l (K k) = z (ψ k) := by
    unfold l
    split
    · rename_i H
      rw [hK.injective H.choose_spec]
    · rename_i H
      exact (H ⟨k, rfl⟩).elim
  have hRight : Tendsto (fun k => (Z (K k) (l (K k))).2) atTop (𝓝 a) := by
    apply hY.congr
    intro k
    change (Z (K k) (z (ψ k))).2 = _
    rw [hAt]
  have hLeft := (scaledEndpoint_first_tendsto l).comp hK.tendsto_atTop
  have hSub : Tendsto (fun k => Z (K k) (l (K k))) atTop (𝓝 (0, a)) := by
    simpa only [Function.comp_def, Prod.eta, Z] using hLeft.prodMk_nhds hRight
  have hAll : Tendsto (fun n => Z n (l n)) atTop (𝓝 (0, a)) := by
    apply Metric.tendsto_atTop.mpr
    intro η hη
    obtain ⟨i, hi⟩ := Metric.tendsto_atTop.mp hSub η hη
    obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp (scaledEndpoint_rounded_tendsto a) η hη
    refine ⟨max (K i) j, ?_⟩
    intro n hn
    by_cases he : ∃ k, K k = n
    · obtain ⟨k, rfl⟩ := he
      apply hi
      exact hK.le_iff_le.mp ((le_max_left _ j).trans hn)
    · have hEq : l n = ⌊centeredRedEndpoint a n⌋ := by simp [l, he]
      rw [hEq]
      exact hj n ((le_max_right (K i) _).trans hn)
  have hLimit := actualMarkedBridgeCycleArityProbability_weak_limit p
    (fun n => (-1, l n)) a (Eventually.of_forall fun _ => rfl) hAll
  rw [actualArityBridgeCandidateRooted_eq_radialExcursion] at hLimit
  have hTest : Tendsto (fun n => E n (l n)) atTop (𝓝 L) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).1 hLimit f
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (hTest.comp hK.tendsto_atTop) ε hε
  have hDist := hk k le_rfl
  change dist (E (K k) (l (K k))) L < ε at hDist
  rw [Real.dist_eq, hAt] at hDist
  exact (not_lt_of_ge (hError (ψ k))) hDist

end WP.V5.Brownian.BC.OrdinaryOffspring
