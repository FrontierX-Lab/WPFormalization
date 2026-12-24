import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.Certificate
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.FourRemainderMajorantDefinitions
import Papers.WP.Proof.HigherOrder.RecursiveRemainderProof
import Papers.WP.Proof.Marked.UniformCorrectionBounds
import Papers.WP.Proof.HigherOrder.SmallWeightRegion

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialRemainder
open Set WP.HigherOrder WP.V5.Task2.HigherOrder.Remaining
open WP.V5.PolynomialCertificate.Completion
open scoped ENNReal

lemma normalized_remainder_of_bound (err S h D B : ℝ) (L : ℕ) (hS : 0 < S) (hh : 0 < h)
    (he : |err|  ≤  D * B^L * S^(2 * L) / h^L) : |err| * h^L / S^(2 * L)  ≤  D * B^L := by
  apply (div_le_iff₀ (pow_pos hS _)).2
  have hhL := pow_pos hh L
  have he' := (le_div_iff₀ hhL).1 he
  exact he'

lemma profile_weight_scale_mono (M N L : ℕ) (hMN : N  ≤  M) (d : List ℕ) :
    profileOrderWeight (N : ℝ) L d  ≤  profileOrderWeight (M : ℝ) L d := by
  have hm : (N : ℝ)  ≤  M := by exact_mod_cast hMN
  have hh := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg L : (0 : ℝ)  ≤  L)
  unfold profileOrderWeight
  linarith

lemma scalar_weight_scale_mono (M N L p : ℕ) (hMN : N  ≤  M) :
    scalarOrderWeight (N : ℝ) L p  ≤  scalarOrderWeight (M : ℝ) L p := by
  have hm : (N : ℝ)  ≤  M := by exact_mod_cast hMN
  have hh := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg L : (0 : ℝ)  ≤  L)
  unfold scalarOrderWeight
  linarith

lemma actual_raw_remainder_sup_bound (P : PsiTheory) :
    ∃ (D B : ℝ) (N : ℕ), 0 < D ∧ 0 < B ∧ 2 ≤ N ∧ ∀ M : ℕ, N ≤ M →
      ∀ row L, rawRemainderSup P M L row  ≤  ENNReal.ofReal (D * B^L) := by
  obtain ⟨D,B,N,hD,hB,hN,hprofile,hscalar⟩ := canonical_uniform_recursive_remainders P
  refine ⟨D,B,N,hD,hB,hN,?_⟩
  intro M hNM row L
  by_cases hL0 : L=0
  · simp only [rawRemainderSup,hL0,ite_true]
    exact bot_le
  have hL : 1 ≤ L := by omega
  have hscalar' (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p) (hh : 1 ≤ complexity g p)
      (Y : ℝ) (hY : Y∈Icc (0 : ℝ) y₀) :
      |cuspTrueRemainder P g p Y L|  ≤  D * B^L * scalarOrderWeight (M : ℝ) L p^(2 * L) / (complexity g p : ℝ)^L ∧
      |genusTrueRemainder P g p Y L|  ≤  D * B^L * scalarOrderWeight (M : ℝ) L p^(2 * L) / (complexity g p : ℝ)^L := by
    have hold := hscalar g p hp hs hh L hL Y hY
    have hw := pow_le_pow_left₀ (show 0 ≤ scalarOrderWeight (N : ℝ) L p by unfold scalarOrderWeight; positivity)
      (scalar_weight_scale_mono M N L p hNM) (2 * L)
    have hnew := hold.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw (mul_nonneg hD.le (pow_nonneg hB.le L))) (by positivity))
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hnew,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hnew⟩
  cases row
  · simp only [rawRemainderSup,ite_false,hL0]
    apply iSup_le; intro g
    apply iSup_le; intro d
    apply iSup_le; intro hd
    apply iSup_le; intro hs
    apply iSup_le; intro hh
    apply iSup_le; intro Y
    apply iSup_le; intro hY
    apply ENNReal.ofReal_le_ofReal
    have hold := hprofile g d hd hs hh L hL Y hY
    have hw := pow_le_pow_left₀ (show 0 ≤ profileOrderWeight (N : ℝ) L d by unfold profileOrderWeight; positivity)
      (profile_weight_scale_mono M N L hNM d) (2 * L)
    have he := hold.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw (mul_nonneg hD.le (pow_nonneg hB.le L))) (by positivity))
    exact normalized_remainder_of_bound _ _ _ D B L (by
      unfold profileOrderWeight
      have hp : (0 : ℝ) < d.length := by exact_mod_cast (by omega : 0 < d.length)
      positivity) (by exact_mod_cast (by omega : 0 < complexity g d.length)) he
  · simp only [rawRemainderSup,ite_false,hL0]
    apply iSup_le; intro g
    apply iSup_le; intro p
    apply iSup_le; intro hp
    apply iSup_le; intro hs
    apply iSup_le; intro hh
    apply iSup_le; intro Y
    apply iSup_le; intro hY
    apply ENNReal.ofReal_le_ofReal
    exact normalized_remainder_of_bound _ _ _ D B L (by
      unfold scalarOrderWeight
      have hp' : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      positivity) (by exact_mod_cast (by omega : 0 < complexity g p)) (hscalar' g p hp hs hh Y hY).1
  · simp only [rawRemainderSup,ite_false,hL0]
    apply iSup_le; intro g
    apply iSup_le; intro p
    apply iSup_le; intro hp
    apply iSup_le; intro hs
    apply iSup_le; intro hh
    apply iSup_le; intro Y
    apply iSup_le; intro hY
    apply ENNReal.ofReal_le_ofReal
    exact normalized_remainder_of_bound _ _ _ D B L (by
      unfold scalarOrderWeight
      have hp' : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      positivity) (by exact_mod_cast (by omega : 0 < complexity g p)) (hscalar' g p (by omega) hs hh Y hY).2
  · simp only [rawRemainderSup,ite_false,hL0]
    apply iSup_le; intro g
    apply iSup_le; intro hs
    apply iSup_le; intro hh
    apply iSup_le; intro Y
    apply iSup_le; intro hY
    apply ENNReal.ofReal_le_ofReal
    exact normalized_remainder_of_bound _ _ _ D B L (by unfold scalarOrderWeight; positivity)
      (by exact_mod_cast (by omega : 0 < complexity g 1)) (hscalar' g 1 le_rfl hs hh Y hY).2

def actualErrorSeries (P : PsiTheory) (M : ℕ) : FourSeries := fun row =>
  PowerSeries.mk (fun L => (rawRemainderSup P M L row).toReal)

lemma actual_error_series_represents (P : PsiTheory) (M : ℕ)
    (hf : ∀ row L, rawRemainderSup P M L row ≠ ⊤) : RepresentsRemainderSup P M (actualErrorSeries P M) := by
  intro row L
  refine ⟨hf row L,?_,?_⟩
  · exact ENNReal.toReal_nonneg
  · simp only [actualErrorSeries,PowerSeries.coeff_mk,ENNReal.ofReal_toReal (hf row L)]

lemma actual_error_series_constant (P : PsiTheory) (M : ℕ) :
    ∀ row, PowerSeries.constantCoeff (actualErrorSeries P M row)=0 := by
  intro row
  rw [←PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [actualErrorSeries,PowerSeries.coeff_mk,rawRemainderSup,ite_true,ENNReal.toReal_zero]

end WP.V5.PolynomialRemainder
