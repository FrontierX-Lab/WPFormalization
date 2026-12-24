import Papers.WP.Proof.HigherOrder.UnmarkedVolumeProof
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.FixedCuspStepLimit
import Papers.WP.Proof.Marked.UnmarkedReduction
import Mathlib.Algebra.Order.Field.GeomSum
import Papers.WP.Proof.HigherOrder.V5SingleWeightRemainderAlgebra

noncomputable section
set_option autoImplicit false
universe u v
open Filter PowerSeries
open scoped Topology

namespace WP.Analysis

/-- The effective Gevrey-two sequence estimate is invariant under positive
rescaling of the original inverse-genus parameter. -/
lemma GevreyTwoSequence.scale_mul (scale F : ℕ → ℝ) (f : HigherOrder.Series)
    (hF : GevreyTwoSequence scale F f) (a : ℝ) (ha : 0 < a) :
    GevreyTwoSequence (fun n => a * scale n) F (PowerSeries.rescale a f) := by
  obtain ⟨C, B, c, N, hC, hB, hc, herr⟩ := hF
  refine ⟨C, a * B, c / Real.sqrt a, N, hC, mul_pos ha hB, div_pos hc (Real.sqrt_pos.mpr ha), ?_⟩
  intro n hn
  obtain ⟨hs, hstep⟩ := herr n hn
  refine ⟨mul_pos ha hs, ?_⟩
  intro K hK
  have hWindow : (K : ℝ) ≤ c * Real.sqrt (scale n) := by
    rw [Real.sqrt_mul ha.le, div_mul_eq_mul_div] at hK
    have he : c * (√a * √(scale n)) / √a = c * √(scale n) := by
      field_simp [(Real.sqrt_pos.mpr ha).ne']
    exact hK.trans_eq he
  have hTrunc : inversePowerTruncation (PowerSeries.rescale a f) K (a * scale n) =
      inversePowerTruncation f K (scale n) := by
    unfold inversePowerTruncation
    apply Finset.sum_congr rfl
    intro j _
    rw [PowerSeries.coeff_rescale, mul_pow, mul_div_mul_left _ _ (pow_ne_zero j ha.ne')]
  rw [hTrunc]
  have := hstep K hWindow
  apply this.trans_eq
  rw [mul_pow, mul_pow]
  field_simp

end WP.Analysis

namespace WP.V5.Spectral.RecordsProof
open WP.External WP.HigherOrder Real

private def closedCuspRationalSeries : HigherOrder.Series := PowerSeries.mk (fun _ => 1)

/-- Formal series of the original normalized closed inverse cusp step. -/
def closedNormalizedCuspStepSeries (P : PsiTheory) : HigherOrder.Series :=
  closedCuspRationalSeries * PowerSeries.rescale (1 / 2 : ℝ) (complexityShift 2 (formalCusp P 0 0))

@[simp] theorem closedNormalizedCuspStepSeries_constant (P : PsiTheory) :
    constantCoeff (closedNormalizedCuspStepSeries P) = 1 := by
  simp only [closedNormalizedCuspStepSeries, map_mul, ← coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_rescale, pow_zero, one_mul, closedCuspRationalSeries, PowerSeries.coeff_mk]
  rw [coeff_zero_eq_constantCoeff, complexityShift_constant, formalCusp_constant]

private theorem normalized_closed_cusp_rational_factor :
    Analysis.GevreyTwoSequence (fun g => (g : ℝ))
      (fun g => (g : ℝ) / ((g : ℝ) - 1)) closedCuspRationalSeries := by
  refine ⟨2, 1, 1, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro g hg
  have hg₂ : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hg₀ : 0 < (g : ℝ) := by linarith
  have hinv : (g : ℝ)⁻¹ < 1 := (inv_lt_one₀ hg₀).2 (by linarith)
  refine ⟨hg₀, ?_⟩
  intro J _
  have hEq : Analysis.inversePowerTruncation closedCuspRationalSeries J g =
      (1 - (g : ℝ)⁻¹ ^ (J + 1)) / (1 - (g : ℝ)⁻¹) := by
    simp only [Analysis.inversePowerTruncation, closedCuspRationalSeries, PowerSeries.coeff_mk,
      one_div, ← inv_pow]
    rw [geom_sum_eq hinv.ne]
    rw [← neg_div_neg_eq ((g : ℝ)⁻¹ ^ (J + 1) - 1) ((g : ℝ)⁻¹ - 1), neg_sub, neg_sub]
  have hFactor : (g : ℝ) / ((g : ℝ) - 1) = (1 - (g : ℝ)⁻¹)⁻¹ := by
    field_simp [hg₀.ne', show (g : ℝ) - 1 ≠ 0 by linarith]
  have hTerm : (1 - (g : ℝ)⁻¹)⁻¹ -
      (1 - (g : ℝ)⁻¹ ^ (J + 1)) / (1 - (g : ℝ)⁻¹) =
        (1 - (g : ℝ)⁻¹)⁻¹ / (g : ℝ) ^ (J + 1) := by
    rw [inv_pow, div_eq_mul_inv]
    ring
  change |(g : ℝ) / ((g : ℝ) - 1) - Analysis.inversePowerTruncation closedCuspRationalSeries J g| ≤ _
  have hNonneg : 0 ≤ (1 - (g : ℝ)⁻¹)⁻¹ / (g : ℝ) ^ (J + 1) :=
    div_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hinv.le)) (by positivity)
  rw [hEq, hFactor, hTerm, abs_of_nonneg hNonneg, one_pow, mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hInv : (1 - (g : ℝ)⁻¹)⁻¹ ≤ 2 := by
    rw [← hFactor]
    exact (div_le_iff₀ (by linarith : 0 < (g : ℝ) - 1)).2 (by linarith)
  have hFac : (1 : ℝ) ≤ (J + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  exact hInv.trans (by nlinarith)

/-- The exact n=0 normalized inverse cusp step used as a common denominator
for the nonseparating kernel. It has the existing unmarked cusp series in
inverse genus, with the explicit geometric factor from the original scale. -/
theorem actual_closed_normalized_cusp_step_gevrey {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) :
    Analysis.GevreyTwoSequence (fun g => (g : ℝ))
      (fun g => (8 * Real.pi ^ 2) * (g : ℝ) * cuspVolume G g 0 / cuspVolume G g 1)
      (closedNormalizedCuspStepSeries P) := by
  have hScale := Analysis.complexity_real_tendsto_atTop 0
  have hshift := Analysis.GevreyTwoSequence.shift _ _ hScale _ (unmarked_cusp_gevrey_two_sequence P) 2
  have hrescale := Analysis.GevreyTwoSequence.scale_mul _ _ _ hshift (1 / 2 : ℝ) (by norm_num)
  have hCusp := Analysis.GevreyTwoSequence.congr_scale _ (fun g => (g : ℝ)) _ _ hrescale (by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with g hg
    have hComplexity : (complexity g 0 : ℝ) = 2 * (g : ℝ) - 2 := by
      unfold complexity
      rw [Nat.add_zero, Nat.cast_sub (by omega), Nat.cast_mul]
      norm_num
    simp only [hComplexity]
    ring)
  have hProduct := Analysis.GevreyTwoSequence.mul _ _ _ tendsto_natCast_atTop_atTop _ _
    normalized_closed_cusp_rational_factor hCusp
  apply Analysis.GevreyTwoSequence.congr _ _ _ _ hProduct
  have hNe := (LeadingPantsVolumeProof.fixed_cusp_step_tendsto G 1).eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hNe] with g hg hstep
  have hV := (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hstep).2).2
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  rw [Geometry.cuspVolume_eq_volumeModel P G g 0 (by unfold Stable; omega),
    Geometry.cuspVolume_eq_volumeModel P G g 1 (by unfold Stable; omega)]
  rw [Geometry.cuspVolume_eq_volumeModel P G g 1 (by unfold Stable; omega)] at hV
  have hvol := unmarked_reduction_volume_proof P g hg
  change volumeModel P g 0 = volumeModel P g 1 * cuspCorrection P g 0 0 /
    (4 * Real.pi ^ 2 * (2 * (g : ℝ) - 2)) at hvol
  rw [hvol]
  field_simp [hV, Real.pi_ne_zero, show (g : ℝ) - 1 ≠ 0 by linarith]
  <;> ring

end WP.V5.Spectral.RecordsProof

namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.HigherOrder Real Filter PowerSeries
open scoped Topology

/-- Replace the square-root Gevrey window by the source's polynomial genus
budget for the single closed cusp denominator. The power series retains its
true constant coefficient. -/
theorem actual_closed_normalized_cusp_step_estimates {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) : ∃ C : ℕ, 2 ≤ C ∧ ∀ q : ℕ, 1 ≤ q →
      let S := closedNormalizedCuspStepSeries P
      let A := ((C * (q + 3) : ℕ) : ℝ) ^ C
      (∀ i ≤ q, |PowerSeries.coeff i S| ≤ A ^ i) ∧
      ∀ g k : ℕ, A ≤ g → 1 ≤ k → k ≤ q →
        |(8 * Real.pi ^ 2) * (g : ℝ) * cuspVolume G g 0 / cuspVolume G g 1 -
          truncationValue S k (1 / (g : ℝ))| ≤ A ^ k / (g : ℝ) ^ k := by
  have hGts := actual_closed_normalized_cusp_step_gevrey G
  let S := closedNormalizedCuspStepSeries P
  have hS : constantCoeff S = 1 := closedNormalizedCuspStepSeries_constant P
  have hs : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨C₁, B₁, hC₁, hB₁, hcoeff⟩ := Analysis.GevreyTwoSequence.coeff_bound _ _ hs S hGts
  obtain ⟨C₂, B₂, c, N, hC₂, hB₂, hc, hErr⟩ := hGts
  obtain ⟨R, hR⟩ := exists_nat_gt (max (2 : ℝ) (max N (max c⁻¹ (max (C₁ * B₁) (C₂ * B₂)))))
  let C := max 4 R
  have hC : 4 ≤ C := le_max_left _ _
  have hRC : (R : ℝ) ≤ C := by exact_mod_cast (le_max_right 4 R)
  have hNR : (N : ℝ) ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR.le
  have hInvR : c⁻¹ ≤ R := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR.le
  obtain ⟨D, hD⟩ := exists_nat_gt (max (C : ℝ) (max C₁ (max B₁ (max C₂ B₂))))
  have hCD : C ≤ D := by exact_mod_cast (le_max_left _ _).trans hD.le
  have hRD : (R : ℝ) ≤ D := hRC.trans (by exact_mod_cast hCD)
  have hC₁D : C₁ ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans hD.le
  have hB₁D : B₁ ≤ D := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hD.le
  have hC₂D : C₂ ≤ D := ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hD.le
  have hB₂D : B₂ ≤ D := ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hD.le
  refine ⟨D, by omega, ?_⟩
  intro q hq
  let v := ((D * (q + 3) : ℕ) : ℝ)
  let A := v ^ D
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hq3 : (1 : ℝ) ≤ ((q + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ q + 3 by omega)
  have hv₀ : v = (D : ℝ) * ((q + 3 : ℕ) : ℝ) := Nat.cast_mul _ _
  have hvD : (D : ℝ) ≤ v := by rw [hv₀]; exact le_mul_of_one_le_right (by positivity) hq3
  have hvq : (q : ℝ) ≤ v := by
    rw [hv₀]
    exact (by exact_mod_cast (Nat.le_add_right q 3) : (q : ℝ) ≤ (q + 3 : ℕ)).trans
      (le_mul_of_one_le_left (by positivity) hD1)
  have hv1 : 1 ≤ v := hD1.trans hvD
  have hCost (U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) (hUv : U ≤ v) (hVv : V ≤ v)
      (i : ℕ) (hi : 1 ≤ i) (hiq : i ≤ q) : U * V ^ i * (i.factorial : ℝ) ^ 2 ≤ A ^ i := by
    have hiq' : (i : ℝ) ≤ v := (by exact_mod_cast hiq : (i : ℝ) ≤ q).trans hvq
    have hFac : (i.factorial : ℝ) ≤ v ^ i :=
      (by exact_mod_cast Nat.factorial_le_pow i : (i.factorial : ℝ) ≤ (i : ℝ) ^ i).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg i) hiq' i)
    have hUv' : U ≤ v ^ i := hUv.trans (le_self_pow₀ hv1 (by omega))
    calc
      _ ≤ v ^ i * v ^ i * (v ^ i) ^ 2 := by gcongr
      _ = (v ^ i) ^ 4 := by ring
      _ = (v ^ 4) ^ i := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hv1 (by omega)) i
  refine ⟨?_, ?_⟩
  · intro i hi
    by_cases hi₀ : i = 0
    · subst i
      simp only [coeff_zero_eq_constantCoeff, closedNormalizedCuspStepSeries_constant, abs_one, pow_zero, le_refl]
    · exact (hcoeff i).trans (hCost C₁ B₁ hC₁.le hB₁.le (hC₁D.trans hvD) (hB₁D.trans hvD) i (by omega) hi)
  · intro g k hAg hk hkq
    have hg : N ≤ g := by
      have hh := hNR.trans (hRD.trans (hvD.trans ((le_self_pow₀ hv1 (by omega)).trans hAg)))
      exact_mod_cast hh
    obtain ⟨hg₀, hStep⟩ := hErr g hg
    have hvRoot : v ≤ sqrt g := (sq_le_sq₀ (by linarith) (sqrt_nonneg g)).mp (by
      rw [sq_sqrt hg₀.le]
      exact (pow_le_pow_right₀ hv1 (by omega)).trans hAg)
    have hkWindow : ((k - 1 : ℕ) : ℝ) ≤ c * sqrt g := by
      have hv1' : 1 ≤ c * (D : ℝ) := by
        have hh := hInvR.trans hRD
        have hh' := (div_le_iff₀ hc).mp (show (1 : ℝ) / c ≤ D by simpa only [one_div] using hh)
        simpa only [mul_comm c (D : ℝ)] using hh'
      have hh : (q : ℝ) ≤ c * v := by
        rw [hv₀, ← mul_assoc]
        exact (by exact_mod_cast (Nat.le_add_right q 3) : (q : ℝ) ≤ (q + 3 : ℕ)).trans
          (le_mul_of_one_le_left (by positivity) hv1')
      have hlt : ((k - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast (show k - 1 ≤ q by omega)
      exact hlt.trans (hh.trans (mul_le_mul_of_nonneg_left hvRoot hc.le))
    have hk₁ : k - 1 + 1 = k := by omega
    have hPrefix : Analysis.inversePowerTruncation S (k - 1) g = truncationValue S k (1 / (g : ℝ)) := by
      simp only [Analysis.inversePowerTruncation, truncationValue, hk₁, div_pow, one_pow]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_eq_mul_inv, one_div]
    rw [← hPrefix]
    apply (hStep (k - 1) hkWindow).trans
    rw [hk₁]
    exact div_le_div_of_nonneg_right
      (hCost C₂ B₂ hC₂.le hB₂.le (hC₂D.trans hvD) (hB₂D.trans hvD) k hk hkq) (by positivity)

end WP.V5.Spectral.RecordsProof
