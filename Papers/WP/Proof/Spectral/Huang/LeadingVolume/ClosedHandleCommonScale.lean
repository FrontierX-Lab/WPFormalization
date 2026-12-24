import Papers.WP.Proof.Spectral.Huang.LeadingVolume.MarkedScalarCommonScale
import Papers.WP.Proof.HigherOrder.V5EndpointGenusScaling

/-! The first handle removal of a closed surface has the same finite
control after the one-marked complexity is placed on the common scale. -/

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.HigherOrder WP.Analysis Filter PowerSeries

def physicalClosedHandleSeries (P : PsiTheory) : Series :=
  formalGenus P 0 1 * complexityShift 1 (formalCusp P 0 2) *
    (complexityShift 1 (formalCusp P 0 0))⁻¹

theorem actual_closed_handle_factor_common_scale {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ D : ℝ, ∃ K : ℕ, 4 ≤ D ∧ ∀ s g : ℕ, 1 ≤ s → K ≤ g →
      ∀ h c : ℝ, |c| ≤ 1 → h-c = (complexity g 1 : ℝ) / s →
      ∀ J : ℕ, 1 ≤ J → D * ((J : ℝ)+1) ≤ h →
      ScalarFiniteExpansionAt (cuspVolume G (g-1) 2 / cuspVolume G g 0)
        (complexityShift c (physicalScalarFactorSeries s (physicalClosedHandleSeries P)))
        h (D*((J : ℝ)+1)) J := by
  let F := physicalClosedHandleSeries P
  let u (g : ℕ) := cuspVolume G (g-1) 2 / cuspVolume G g 0
  let a (g : ℕ) := (complexity g 1 : ℝ)
  have hSource : GevreyOneSequence a u F := (actual_unmarked_scalar_sequences G).2
  obtain ⟨Ca, Ba, hCa, hBa, hCoeff⟩ :=
    GevreyOneSequence.coeff_bound a u (complexity_real_tendsto_atTop 1) F hSource
  obtain ⟨Cr, Br, q, K, hCr, hBr, hq, hError⟩ := hSource
  let C := Ca + Cr
  let B := Ba + Br
  let D₀ := scalarFiniteOrderBudget C B
  let D := D₀ + 2/q + 2
  have hD₀ : 4 ≤ D₀ := by
    unfold D₀ scalarFiniteOrderBudget
    have h : 0 ≤ 4*(C+1)*B + (5*C+1)*(4*(B+2)*Real.exp 1) + 8*(B+2) := by positivity
    linarith
  have hD₀D : D₀ ≤ D := by
    unfold D
    have hq0 : 0 ≤ 2/q := by positivity
    linarith
  refine ⟨D, K, hD₀.trans hD₀D, ?_⟩
  intro s g hs hg h c hc hScale J hJ hWin
  let S := physicalScalarFactorSeries s F
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : 0 < (s : ℝ) := by linarith
  have hS0 : PowerSeries.constantCoeff S = 1 := by
    unfold S physicalScalarFactorSeries F physicalClosedHandleSeries
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
      pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  have hS (j : ℕ) : |PowerSeries.coeff j S| ≤ C*B^j*(j.factorial:ℝ) := by
    unfold S physicalScalarFactorSeries
    rw [PowerSeries.coeff_rescale, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs0.le) _)]
    have hv := pow_le_one₀ (inv_nonneg.mpr hs0.le) (inv_le_one_of_one_le₀ hs1) (n := j)
    calc
      _ ≤ |PowerSeries.coeff j F| := mul_le_of_le_one_left (abs_nonneg _) hv
      _ ≤ _ := (hCoeff j).trans (by
        have hCC : Ca ≤ C := le_add_of_nonneg_right hCr.le
        have hBC : Ba ≤ B := le_add_of_nonneg_right hBr.le
        gcongr)
  have hh : 0 < h := by
    exact (show 0 < D*((J : ℝ)+1) by
      have hD : 0 < D := (by norm_num : (0 : ℝ) < 4).trans_le (hD₀.trans hD₀D)
      positivity).trans_le hWin
  have hh₂ : 2 ≤ h := by
    have hD : 2 ≤ D := (by norm_num : (2 : ℝ) ≤ 4).trans (hD₀.trans hD₀D)
    exact (hD.trans (le_mul_of_one_le_right (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) J]))).trans hWin
  have hc1 : c ≤ 1 := (le_abs_self _).trans hc
  have hhHalf : h/2 ≤ h-c := by linarith
  have h0 : 0 < h-c := by linarith
  have ha0 : 0 < a g := (hError g hg).1
  have hCmp : h-c ≤ a g := by
    change h-c = a g / (s : ℝ) at hScale
    rw [hScale]
    exact div_le_self ha0.le hs1
  have hOld (k : ℕ) (hk : 1 ≤ k) (hkJ : k ≤ J) :
      |u g - truncationValue S k (1/(h-c))| ≤
        C*B^k*(k.factorial:ℝ)/(h-c)^k := by
    have hJr : (k : ℝ) ≤ (J : ℝ)+1 := by exact_mod_cast (show k ≤ J+1 by omega)
    have hQD : 2/q ≤ D := by
      unfold D
      linarith
    have hJH : (k : ℝ) ≤ q * a g := by
      have h := (mul_le_mul hQD hJr (Nat.cast_nonneg _) (by positivity : 0 ≤ D)).trans hWin
      have h' := mul_le_mul_of_nonneg_left h hq.le
      have he : q * (2/q*(k : ℝ)) = 2*(k : ℝ) := by field_simp [hq.ne']
      rw [he] at h'
      nlinarith only [h', mul_le_mul_of_nonneg_left (hhHalf.trans hCmp) hq.le]
    have hKw : ((k-1:ℕ):ℝ) ≤ q*a g :=
      (Nat.cast_le.mpr (by omega : k-1 ≤ k)).trans hJH
    have hr := (hError g hg).2 (k-1) hKw
    have hT : truncationValue S k (1/(h-c)) = inversePowerTruncation F (k-1) (a g) := by
      change h-c = a g / (s : ℝ) at hScale
      have he : h-c = ((s : ℝ))⁻¹ * a g := by rw [hScale, div_eq_inv_mul]
      have htr : truncationValue S k (1/(h-c)) = inversePowerTruncation S (k-1) (h-c) := by
        simp only [inversePowerTruncation, truncationValue, Nat.sub_add_cancel hk, div_pow,
          one_pow, mul_one_div]
      rw [htr, he]
      exact inversePowerTruncation_scale F (k-1) _ _ (inv_ne_zero hs0.ne')
    rw [hT]
    rw [Nat.sub_add_cancel hk] at hr
    refine hr.trans ?_
    have hRC : Cr ≤ C := le_add_of_nonneg_left hCa.le
    have hRB : Br ≤ B := le_add_of_nonneg_left hBa.le
    gcongr
  have hWin₀ : D₀*((J : ℝ)+1) ≤ h :=
    (mul_le_mul_of_nonneg_right hD₀D (by positivity)).trans hWin
  have hF :=
    (scalar_factor_finite_expansion (u g) S C B (by positivity) (by positivity) hS0 hS).2
      h c hc J hJ hWin₀
  have hR : D₀*((J : ℝ)+1) ≤ D*((J : ℝ)+1) := mul_le_mul_of_nonneg_right hD₀D (by positivity)
  refine ⟨?_, ?_⟩
  · intro j hj
    exact (hF.1 j hj).trans (pow_le_pow_left₀ (by positivity) hR _)
  · intro k hk hkJ
    exact (hF.2 hOld k hk hkJ).trans
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hR hh.le) _)

end WP.V5.Spectral.LeadingPantsVolumeProof
