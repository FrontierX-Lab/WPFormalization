import Papers.WP.Proof.Analysis.Cohomology.ActualFourMarkedIntrinsicLogarithmicClass
import Papers.WP.Proof.Analysis.Cohomology.ActualFourMarkedPureIdentification
import Papers.WP.Proof.Local.WeilPetersson.ShiftedCohomologicalVolume

/-! The proper class of the actual four-marked stable logarithmic cut gives
the mixed pairing and the fixed shifted cohomological polynomial. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.MarkedFubiniStudy

open ProjectiveRealCohomology ProjectiveCohomologyComputation
open WP.External

attribute [local instance] actualFourMarkedCohomologyCommRing

/-- Every mixed product of the original stable logarithmic class and the
four true cotangent classes has its actual top-degree pairing. -/
theorem actualFourMarkedIntrinsicLogarithmicClass_mixed (m : ℕ) (d : Fin 4 → ℕ) :
    realTotalPairing (actualFourMarkedIntrinsicLogarithmicClass ^ m *
      ∏ i, actualFourMarkedPsiClass i ^ d i) = if m + ∑ i, d i = 1 then 1 else 0 := by
  let c := realProjectiveDGA.evenToTotal realCurvatureClass
  have hPsi (i : Fin 4) : actualFourMarkedPsiClass i = c := by
    unfold actualFourMarkedPsiClass c realCurvatureClass
    rw [actualFourMarkedPsiCycle_eq]
  have hK : actualFourMarkedIntrinsicLogarithmicClass = c :=
    (actualFourMarkedIntrinsicLogarithmicClass_eq_psi 0).trans (hPsi 0)
  let n := m + ∑ i, d i
  have hE : realProjectiveDualNumberEquiv c = DualNumber.eps :=
    realProjectiveDualNumberEquiv_curvature
  have hPower : actualFourMarkedIntrinsicLogarithmicClass ^ m *
      ∏ i, actualFourMarkedPsiClass i ^ d i = c ^ n := by
    simp only [hK, hPsi, Finset.prod_pow_eq_pow_sum, n, pow_add]
  change realTotalPairing _ = if n = 1 then 1 else 0
  rw [hPower, ← realProjectiveDualNumberEquiv_integral, map_pow, hE]
  by_cases h : n = 1
  · rw [h, pow_one, DualNumber.snd_eps, ite_eq_left rfl]
  · by_cases h0 : n = 0
    · simp [h0]
    · have h2 : 2 ≤ n := by omega
      have hz : (DualNumber.eps : DualNumber ℝ) ^ n = 0 :=
        pow_eq_zero_of_le h2 DualNumber.eps_pow_two
      simp [hz, h]

/-- The mixed transformation in dimension one uses the actual original
four-marked intersection classes and the literal finite background sum. -/
theorem actualFourMarkedIntrinsicLogarithmicClass_kappa_psi (P : WP.PsiTheory) (d : Fin 4 → ℕ)
    (h : ∑ i, d i ≤ WP.dimension 0 4) :
    realTotalPairing (actualFourMarkedIntrinsicLogarithmicClass ^ (WP.dimension 0 4 - ∑ i, d i) *
      ∏ i, actualFourMarkedPsiClass i ^ d i) / (WP.dimension 0 4 - ∑ i, d i).factorial =
      WP.External.kappaPsiSum P 0 (List.ofFn d) := by
  have hDim : WP.dimension 0 4 = 1 := rfl
  have hOne : WP.dimension 0 4 - ∑ i, d i + ∑ i, d i = 1 :=
    (Nat.sub_add_cancel h).trans hDim
  have hF : (WP.dimension 0 4 - ∑ i, d i).factorial = 1 := by
    have hle : WP.dimension 0 4 - ∑ i, d i ≤ 1 := by rw [hDim]; exact Nat.sub_le _ _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hz | h1
    · simp [hz]
    · simp [h1]
  rw [actualFourMarkedIntrinsicLogarithmicClass_mixed, ite_eq_left hOne, hF, Nat.cast_one, div_one]
  have hs : (∑ i, d i) = 0 ∨ (∑ i, d i) = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa only [hDim] using h)
  rcases hs with hs | hs
  · have hd : d = 0 := by
      funext i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (d j))).mp hs i
        (Finset.mem_univ i)
    subst d
    have hDef : WP.deficit 0 (List.ofFn (0 : Fin 4 → ℕ)) = 1 := by decide
    have hPure : WP.pure P 0 [0, 0, 0, 0, 2] = 1 := by
      rw [WP.pure_genus_zero P _ (by decide) (by decide)]
      norm_num
    unfold WP.External.kappaPsiSum
    generalize WP.deficit 0 (List.ofFn (0 : Fin 4 → ℕ)) = a at hDef ⊢
    subst a
    norm_num [WP.backgrounds_one, WP.backgroundDegrees, List.finRange_succ, List.ofFn_succ,
      Fin.prod_univ_one, hPure]
  · have hDef : WP.deficit 0 (List.ofFn d) = 0 := by
      rw [WP.deficit, List.length_ofFn, List.sum_ofFn, hDim, hs]
    have hPure : WP.pure P 0 (List.ofFn d) = 1 := by
      rw [← actualFourMarkedPsi_pure_identification P d (hs.trans hDim.symm)]
      have hTop := actualFourMarkedIntrinsicLogarithmicClass_mixed 0 d
      rw [pow_zero, one_mul, zero_add, ite_eq_left hs] at hTop
      exact hTop
    unfold WP.External.kappaPsiSum
    generalize WP.deficit 0 (List.ofFn d) = a at hDef ⊢
    subst a
    simpa [WP.backgrounds_zero, WP.backgroundDegrees] using hPure.symm

/-- The fixed geometric intersection classes on the original
four-marked parameter curve, in the usual absolute length normalization. -/
def actualFourMarkedIntrinsicClasses : DMClasses.{0} 0 4 where
  Carrier := RealProjectiveCohomology
  psi := actualFourMarkedPsiClass
  kappa₁ := actualFourMarkedIntrinsicLogarithmicClass
  wpClass := (2 * Real.pi ^ 2) • actualFourMarkedIntrinsicLogarithmicClass
  integral := realTotalPairing
  wolpert := rfl
  dimension_vanish m d h := by
    have h' : m + ∑ i, d i ≠ 1 := by
      simpa only [show WP.dimension 0 4 = 1 from rfl] using h
    exact (actualFourMarkedIntrinsicLogarithmicClass_mixed m d).trans (ite_eq_right h')

/-- This fixed realization gives the original pure intersection of the
four marked cotangent classes. -/
theorem actualFourMarkedIntrinsicClasses_pure (P : WP.PsiTheory) (d : Fin 4 → ℕ)
    (h : ∑ i, d i = WP.dimension 0 4) :
    actualFourMarkedIntrinsicClasses.integral
      (∏ i, actualFourMarkedIntrinsicClasses.psi i ^ d i) = WP.pure P 0 (List.ofFn d) :=
  actualFourMarkedPsi_pure_identification P d h

/-- The mixed finite background sum agrees with the fixed actual classes. -/
theorem actualFourMarkedIntrinsicClasses_kappa_psi (P : WP.PsiTheory) (d : Fin 4 → ℕ)
    (h : ∑ i, d i ≤ WP.dimension 0 4) :
    mixedIntegral actualFourMarkedIntrinsicClasses (WP.dimension 0 4 - ∑ i, d i) d /
      (WP.dimension 0 4 - ∑ i, d i).factorial = kappaPsiSum P 0 (List.ofFn d) :=
  actualFourMarkedIntrinsicLogarithmicClass_kappa_psi P d h

/-- With the Liouville factorial, the normalized shifted cohomological
pairing of this actual fixed geometry has its explicit dimension-one value. -/
theorem actualFourMarkedIntrinsicClasses_shifted (L : Fin 4 → ℝ) :
    let D := actualFourMarkedIntrinsicClasses
    D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ WP.dimension 0 4) /
      (WP.dimension 0 4).factorial = 2 * Real.pi ^ 2 + ∑ i, L i ^ 2 / 2 := by
  have hTop (D : DMClasses.{0} 0 4) :
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ WP.dimension 0 4) /
        (WP.dimension 0 4).factorial =
      D.integral (D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) := by
    rw [show WP.dimension 0 4 = 1 from rfl, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  exact (hTop actualFourMarkedIntrinsicClasses).trans
    (actualFourMarkedIntrinsicLogarithmicClass_shifted L)

/-- The fixed boundary polynomial formed from the actual geometric
bracket gives the same normalized shifted cohomological pairing. -/
theorem actualFourMarkedIntrinsicClasses_boundary_polynomial (L : Fin 4 → ℝ) :
    (∑ d ∈ WP.degreeTuples 0 4, geometricBracket actualFourMarkedIntrinsicClasses d *
      ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial)) =
      2 * Real.pi ^ 2 + ∑ i, L i ^ 2 / 2 :=
  (physical_shifted_class_integral_eq_boundary_polynomial actualFourMarkedIntrinsicClasses
    (by decide) L).symm.trans (actualFourMarkedIntrinsicClasses_shifted L)

/-- The fixed actual geometric bracket has the numerical coefficient
of the paper's original boundary polynomial. -/
theorem actualFourMarkedIntrinsicClasses_geometricBracket (P : WP.PsiTheory) (d : Fin 4 → ℕ)
    (h : ∑ i, d i ≤ WP.dimension 0 4) :
    geometricBracket actualFourMarkedIntrinsicClasses d = WP.mixedBracket P 0 (List.ofFn d) := by
  have hst : WP.Stable 0 4 := by decide
  have hm := WP.mixed_transform P 0 (List.ofFn d)
    (by simpa only [List.length_ofFn] using hst)
    (by simpa only [List.sum_ofFn, List.length_ofFn] using h)
  have hk := actualFourMarkedIntrinsicClasses_kappa_psi P d h
  have ho : (∏ i : Fin 4, (WP.oddFactorial (d i) : ℝ)) =
      ((List.ofFn d).map (fun k => (WP.oddFactorial k : ℝ))).prod := by
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  unfold geometricBracket
  rw [ite_eq_left ⟨hst, h⟩]
  dsimp only
  rw [hk, ho]
  have hscale : (4 : ℝ) ^ (List.ofFn d).sum *
      (2 * Real.pi ^ 2) ^ (WP.deficit 0 (List.ofFn d)) ≠ 0 := by
    positivity
  change WP.mixedBracket P 0 (List.ofFn d) /
    ((4 : ℝ) ^ (List.ofFn d).sum * (2 * Real.pi ^ 2) ^ (WP.deficit 0 (List.ofFn d))) =
      ((List.ofFn d).map (fun k => (WP.oddFactorial k : ℝ))).prod *
        kappaPsiSum P 0 (List.ofFn d) at hm
  have he := (div_eq_iff hscale).mp hm
  calc
    _ = ((List.ofFn d).map (fun k => (WP.oddFactorial k : ℝ))).prod *
        kappaPsiSum P 0 (List.ofFn d) *
        ((4 : ℝ) ^ (∑ i, d i) * (2 * Real.pi ^ 2) ^ (WP.dimension 0 4 - ∑ i, d i)) := by ring
    _ = _ := by simpa only [List.sum_ofFn, List.length_ofFn, WP.deficit] using he.symm

/-- The literal fixed numerical boundary model has the same value as the
proper top pairing of these geometric four-marked classes. -/
theorem actualFourMarkedIntrinsicClasses_boundaryVolumeModel (P : WP.PsiTheory) (L : Fin 4 → ℝ) :
    WP.boundaryVolumeModel P 0 4 L = 2 * Real.pi ^ 2 + ∑ i, L i ^ 2 / 2 := by
  rw [← actualFourMarkedIntrinsicClasses_boundary_polynomial L, WP.boundaryVolumeModel]
  apply Finset.sum_congr rfl
  intro d hd
  have h := (WP.mem_degreeTuples_iff 0 4 d).mp hd
  rw [actualFourMarkedIntrinsicClasses_geometricBracket P d h]

end WP.Geometry.MarkedFubiniStudy
