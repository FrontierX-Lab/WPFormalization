import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.CauchyDifferenceBudget
import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.SeriesBudget
import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.CauchyCosine
import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.CauchyExponentialSeries
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun

/-! The actual absolutely convergent Cauchy densities in the leading measure. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.LeadingMeasure
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private abbrev RealL1 := ℝ →₁[(volume : Measure ℝ)] ℝ

private def cauchyPdfL1 (s : ℝ) (hs : 0 < s) : RealL1 :=
  (cauchyScaleDensity_integrable s hs).toL1 (cauchyScaleDensity s)

private theorem norm_cauchyPdfL1 (s : ℝ) (hs : 0 < s) : ‖cauchyPdfL1 s hs‖ = 1 := by
  have h : (∫ x, cauchyScaleDensity s x) = 1 := by
    rw [cauchyScaleDensity_eq_pdf s hs.le]
    apply integral_cauchyPDFReal_eq_one 0
    intro h
    exact hs.ne' (congrArg NNReal.toReal h)
  unfold cauchyPdfL1
  rw [Integrable.norm_toL1_eq_lintegral_norm]
  have hPos (x : ℝ) : 0 ≤ cauchyScaleDensity s x := by unfold cauchyScaleDensity; positivity
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hPos _)]
  rw [← ofReal_integral_eq_lintegral_ofReal (cauchyScaleDensity_integrable s hs)
    (Filter.Eventually.of_forall hPos), h]
  simp

private def weightedDifference (s d : ℝ) (hd : 0 ≤ d) (hs : d < s) : RealL1 :=
  d • ((cauchy_second_difference_budget s d hd hs).1.toL1 (cauchySecondDifference s d))

private theorem norm_weightedDifference_le (s d : ℝ) (hd : 0 ≤ d) (hs : d < s) :
    ‖weightedDifference s d hd hs‖ ≤ 3*d^3/(2*(s-d)^2) := by
  unfold weightedDifference
  obtain ⟨hi,hBd⟩ := cauchy_second_difference_budget s d hd hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd, Integrable.norm_toL1_eq_lintegral_norm]
  simp only [Real.norm_eq_abs]
  have hL := ofReal_integral_eq_lintegral_ofReal hi.abs
    (ae_of_all _ (fun x => abs_nonneg (cauchySecondDifference s d x)))
  rw [← hL, ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)]
  calc
    _ ≤ d * (3*d^2/(2*(s-d)^2)) := mul_le_mul_of_nonneg_left hBd hd
    _ = _ := by ring

private def step (k : ℕ) : ℝ := 1/((k:ℝ)+3)
private def scale (j : ℕ) : ℝ := (j:ℝ)+1/2
private def tailScale (j : ℕ) : ℝ := (j:ℝ)+3/2
private def cube (k : ℕ) : ℝ := 1/((k:ℝ)+3)^3
private def square (j : ℕ) : ℝ := 1/(scale j)^2
private def tailSquare (j : ℕ) : ℝ := 1/(tailScale j)^2

private theorem step_le (k : ℕ) : step k ≤ 1/3 := by
  unfold step
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  linarith only [Nat.cast_nonneg (α := ℝ) k]

private theorem step_lt_scale (k j : ℕ) : step k < scale j := by
  have h := step_le k
  have hj : 0 ≤ (j:ℝ) := by positivity
  unfold scale
  linarith

/-- The Cauchy difference with k≥3 and j≥0, including its original 1/k factor. -/
def mainDensityTerm (k j : ℕ) : RealL1 :=
  weightedDifference (scale j) (step k) (by unfold step; positivity) (step_lt_scale k j)

/-- The remaining k=2 differences with j≥1. The singular endpoint is separate. -/
def tailDensityTerm (j : ℕ) : RealL1 :=
  weightedDifference (tailScale j) (1/2) (by norm_num) (by
    unfold tailScale
    linarith only [Nat.cast_nonneg (α := ℝ) j])

private theorem mainTerm_bound (k j : ℕ) : ‖mainDensityTerm k j‖ ≤ (27/2)*cube k*square j := by
  unfold mainDensityTerm
  have hl : scale j / 3 ≤ scale j - step k := by
    have h := step_le k
    have hj : 0 ≤ (j:ℝ) := by positivity
    unfold scale
    linarith
  calc
    _ ≤ 3*(step k)^3/(2*(scale j-step k)^2) := norm_weightedDifference_le _ _ _ _
    _ ≤ 3*(step k)^3/(2*(scale j/3)^2) := by
      apply div_le_div_of_nonneg_left (by unfold step; positivity) (by unfold scale; positivity)
      have hnon : 0 ≤ scale j / 3 := by unfold scale; positivity
      gcongr
    _ = _ := by
      unfold step cube square
      rw [div_pow, div_pow]
      ring

private theorem tailTerm_bound (j : ℕ) : ‖tailDensityTerm j‖ ≤ (27/64)*tailSquare j := by
  unfold tailDensityTerm
  have hl : 2*tailScale j/3 ≤ tailScale j - 1/2 := by
    have hj : 0 ≤ (j:ℝ) := by positivity
    unfold tailScale
    linarith
  calc
    _ ≤ 3*(1/2)^3/(2*(tailScale j-1/2)^2) := norm_weightedDifference_le _ _ _ _
    _ ≤ 3*(1/2)^3/(2*(2*tailScale j/3)^2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by unfold tailScale; positivity)
      have hnon : 0 ≤ 2*tailScale j/3 := by unfold tailScale; positivity
      gcongr
    _ = _ := by
      unfold tailSquare
      have hNZ : tailScale j ≠ 0 := by unfold tailScale; positivity
      field_simp [hNZ]
      ring

private theorem square_summable : Summable square := by
  apply (summable_nat_add_iff (f := square) 1).mp
  convert leading_cauchy_variation_budget.2.1 using 1
  funext j
  unfold square scale
  push_cast
  congr 2
  ring

private theorem square_sum : (∑' j, square j) = 4 + ∑' j, tailSquare j := by
  rw [square_summable.tsum_eq_zero_add, show square 0 = 4 by norm_num [square,scale]]
  congr 1
  apply tsum_congr
  intro j
  change 1 / (((j+1 : ℕ) : ℝ) + 1/2)^2 = 1 / ((j : ℝ) + 3/2)^2
  push_cast
  congr 2
  ring

private theorem mainTerm_norm_summable (k : ℕ) : Summable (fun j => ‖mainDensityTerm k j‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (mainTerm_bound k)
    (square_summable.mul_left ((27/2)*cube k))

private theorem tailTerm_norm_summable : Summable (fun j => ‖tailDensityTerm j‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) tailTerm_bound
    (leading_cauchy_variation_budget.2.1.mul_left (27/64))

private def mainRow (k : ℕ) : RealL1 := ∑' j, mainDensityTerm k j

private theorem mainRow_bound (k : ℕ) : ‖mainRow k‖ ≤ (27/2)*cube k*(∑' j, square j) := by
  unfold mainRow
  apply (norm_tsum_le_tsum_norm (mainTerm_norm_summable k)).trans
  rw [← tsum_mul_left]
  exact (mainTerm_norm_summable k).tsum_le_tsum (mainTerm_bound k)
    (square_summable.mul_left ((27/2)*cube k))

private theorem mainRow_norm_summable : Summable (fun k => ‖mainRow k‖) := by
  have h : Summable (fun k => (27/2)*cube k*(∑' j, square j)) :=
    (leading_cauchy_variation_budget.1.mul_left (27/2)).mul_right _
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) mainRow_bound h

/-- The absolutely continuous part of the prior signed measure ρ in (5.7).
The only remaining atom is one half of δ₀ from the exceptional k=2,j=0 term. -/
def leadingCauchyDensity : RealL1 :=
  ((1/2 : ℝ) • cauchyPdfL1 1 (by norm_num) - (3 : ℝ) • cauchyPdfL1 (1/2) (by norm_num)) +
    (∑' j, tailDensityTerm j) + ∑' k, mainRow k

set_option maxHeartbeats 2500000 in
-- The variation bound sums both norm majorants and accounts for the atom separately.
/-- The variation budget for the continuous part and the remaining atom. -/
theorem leading_cauchy_density_variation_lt : ‖leadingCauchyDensity‖ + 1/2 < 10 := by
  have hM : ‖∑' k, mainRow k‖ ≤ (27/2)*(∑' k, cube k)*(∑' j, square j) := by
    apply (norm_tsum_le_tsum_norm mainRow_norm_summable).trans
    calc
      _ ≤ ∑' k, (27/2)*cube k*(∑' j, square j) := mainRow_norm_summable.tsum_le_tsum mainRow_bound
        ((leading_cauchy_variation_budget.1.mul_left (27/2)).mul_right _)
      _ = _ := by simp only [tsum_mul_right,tsum_mul_left]
  have hT : ‖∑' j, tailDensityTerm j‖ ≤ (27/64)*(∑' j, tailSquare j) := by
    apply (norm_tsum_le_tsum_norm tailTerm_norm_summable).trans
    rw [← tsum_mul_left]
    exact tailTerm_norm_summable.tsum_le_tsum tailTerm_bound
      (leading_cauchy_variation_budget.2.1.mul_left (27/64))
  have hInitial := norm_sub_le ((1/2 : ℝ) • cauchyPdfL1 1 (by norm_num))
    ((3 : ℝ) • cauchyPdfL1 (1/2) (by norm_num))
  simp only [norm_smul, norm_cauchyPdfL1, mul_one, Real.norm_eq_abs] at hInitial
  norm_num at hInitial
  have hStep : ‖leadingCauchyDensity‖ ≤ 7/2 + ‖∑' j, tailDensityTerm j‖ + ‖∑' k, mainRow k‖ := by
    unfold leadingCauchyDensity
    apply (norm_add_le _ _).trans
    gcongr
    exact (norm_add_le _ _).trans (add_le_add hInitial le_rfl)
  have hB := leading_cauchy_variation_budget.2.2
  change 2 + 27/4 * (∑' k, cube k) * (4 + ∑' j, tailSquare j) +
    27/128 * (∑' j, tailSquare j) < 5 at hB
  rw [square_sum] at hM
  linarith only [hStep,hT,hM,hB]

set_option maxHeartbeats 2500000 in
-- This pairing expands the three integrable densities and evaluates each transform.
private theorem weightedDifference_cosine (s d u : ℝ) (hd : 0 ≤ d) (hs : d < s) :
    cauchyCosinePairing u (weightedDifference s d hd hs) =
      d * cauchyScaleResponse s d |u| := by
  have hS : 0 < s := hd.trans_lt hs
  let C (a r : ℝ) := cauchyScaleDensity a r * Real.cos (r*u)
  have hI (a : ℝ) (ha : 0 < a) : Integrable (C a) := by
    have hC : Continuous fun r : ℝ => Real.cos (r*u) := by fun_prop
    apply (cauchyScaleDensity_integrable a ha).mul_bdd hC.aestronglyMeasurable
    exact ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  unfold weightedDifference
  rw [map_smul, smul_eq_mul, cauchy_cosine_pairing_toL1]
  congr 1
  have hRep (r : ℝ) :
      cauchySecondDifference s d r * Real.cos (r*u) =
        C (s+d) r + C (s-d) r - 2*C s r := by
    unfold cauchySecondDifference C
    ring
  simp only [hRep]
  rw [integral_sub (f := fun r => C (s+d) r + C (s-d) r) (g := fun r => 2*C s r)
    ((hI (s+d) (by linarith)).add (hI _ (sub_pos.mpr hs))) ((hI _ hS).const_mul 2),
    integral_add (hI (s+d) (by linarith)) (hI _ (sub_pos.mpr hs)), integral_const_mul]
  unfold C cauchyScaleResponse
  rw [cauchy_scale_density_cosine _ _ (by linarith),
    cauchy_scale_density_cosine _ _ (sub_pos.mpr hs),
    cauchy_scale_density_cosine _ _ hS]
  ring

private theorem pairing_pdf (s u : ℝ) (hs : 0 < s) :
    cauchyCosinePairing u (cauchyPdfL1 s hs) = Real.exp (-s*|u|) := by
  rw [cauchyPdfL1, cauchy_cosine_pairing_toL1, cauchy_scale_density_cosine _ _ hs]

private theorem pairing_mainRow (u : ℝ) (k : ℕ) (hu : 0 < u) :
    cauchyCosinePairing u (mainRow k) =
      step k * (2 * Real.sinh (step k*u/2)^2 / Real.sinh (u/2)) := by
  unfold mainRow
  rw [(cauchyCosinePairing u).map_tsum (mainTerm_norm_summable k).of_norm]
  simp only [mainDensityTerm, weightedDifference_cosine, abs_of_pos hu, scale]
  rw [tsum_mul_left, cauchy_scale_response_sum _ _ hu]

private theorem pairing_tail (u : ℝ) (hu : 0 < u) :
    cauchyCosinePairing u (∑' j, tailDensityTerm j) =
      (1/2 : ℝ) * ((2 * Real.sinh ((1/2)*u/2)^2 / Real.sinh (u/2)) -
        cauchyScaleResponse (1/2) (1/2) u) := by
  rw [(cauchyCosinePairing u).map_tsum tailTerm_norm_summable.of_norm]
  simp only [tailDensityTerm, weightedDifference_cosine, abs_of_pos hu, tailScale]
  rw [tsum_mul_left]
  have hS := (cauchy_scale_response_summable (1/2) u hu).tsum_eq_zero_add
  norm_num at hS
  rw [cauchy_scale_response_sum _ _ hu] at hS
  have hE : (∑' j : ℕ, cauchyScaleResponse ((j:ℝ)+1+1/2) (1/2) u) =
      ∑' j : ℕ, cauchyScaleResponse ((j:ℝ)+3/2) (1/2) u := by
    apply tsum_congr
    intro j
    congr 1
    ring
  rw [hE] at hS
  linarith only [hS]

set_option maxHeartbeats 2500000 in
-- The readout passes the absolutely convergent series through the continuous pairing.
/-- The original scalar cosine transform of the signed measure in (5.7)–(5.10).
The summable terms are the hyperbolic responses of the actual Cauchy density series. -/
theorem leading_cauchy_cosine_readout (u : ℝ) (hu : 0 < u) :
    (1/2 : ℝ) + cauchyCosinePairing u leadingCauchyDensity =
      -2 * Real.exp (-u/2) +
      (1/2 : ℝ) * (2 * Real.sinh ((1/2)*u/2)^2 / Real.sinh (u/2)) +
      ∑' k : ℕ, (1/((k:ℝ)+3)) *
        (2 * Real.sinh ((1/((k:ℝ)+3))*u/2)^2 / Real.sinh (u/2)) := by
  unfold leadingCauchyDensity
  rw [map_add, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    pairing_pdf, pairing_pdf, abs_of_pos hu, pairing_tail u hu,
    (cauchyCosinePairing u).map_tsum mainRow_norm_summable.of_norm]
  simp only [pairing_mainRow u _ hu, step]
  unfold cauchyScaleResponse
  rw [show -((1/2:ℝ) - 1/2)*u = 0 by ring, Real.exp_zero,
    show -((1/2:ℝ) + 1/2)*u = -1*u by ring,
    show -u/2 = -(1/2:ℝ)*u by ring]
  ring

end WP.V5.Spectral.LeadingMeasure
