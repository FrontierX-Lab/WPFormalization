import Papers.WP.Proof.V5.ShortCurves.Proofs.FS3.SaddleScalars
import Papers.WP.Proof.Volumes.SharpExtractionProof
import Papers.WP.Proof.Volumes.OriginFourierPrefactors
import Papers.WP.Proof.Analysis.PoissonPeakBounds

/-! A genuine standardized coefficient lower bound at every positive saddle
index. The existing all-index extraction estimate and exact normalization
include fixed index one; no diverging-index or density hypothesis is used. -/

noncomputable section
namespace WP.V5.Stage1.ShortFS3
open Set

lemma poisson_center_sqrt_lower (k : ℕ) (hk : 1 ≤ k) :
    1 / Real.exp 1 ≤ poissonCenter k * Real.sqrt (k : ℝ) := by
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hpc : 0 < poissonCenter k := by unfold poissonCenter; positivity
  have hid : Analysis.poissonPeakInverse k * poissonCenter k = 1 := by
    unfold Analysis.poissonPeakInverse poissonCenter
    rw [Real.exp_neg]
    field_simp
  have he := mul_le_mul_of_nonneg_right (Analysis.poissonPeakInverse_le k hk) hpc.le
  rw [hid] at he
  apply (div_le_iff₀ (Real.exp_pos 1)).mpr
  nlinarith only [he]

lemma marked_saddle_denominator_lower_all_indices (P : PsiTheory) :
    ∃ d : ℝ, 0 < d ∧ ∃ G : ℕ, ∀ g : ℕ, G ≤ g →
      ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ioo (0 : ℝ) xCritical,
      (k : ℝ) = (complexity g 1 : ℝ)*Psi x →
      d ≤ Real.sqrt ((complexity g 1 : ℝ)*euler Psi x) * cuspMass P g 1 k x := by
  obtain ⟨C,hC,Gc,hcoeff⟩ := sharp_extraction_proof P 1 (by omega)
  obtain ⟨_c,B,_hc,hB,hmodel⟩ := TightSeparating.marked_model_sandwich_all_stable P 1 (by omega)
  obtain ⟨N,hN⟩ := exists_nat_ge (2*C)
  let d : ℝ := 1/(2*Real.pi*Real.exp 1*B)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d,hd,Gc+N+2,?_⟩
  intro g hg k hk x hx hroot
  have hs : Stable g 1 := by unfold Stable; omega
  have hh : 0 < (complexity g 1 : ℝ) := by
    exact_mod_cast (show 0 < complexity g 1 by unfold complexity; omega)
  have hNh : (N : ℝ) ≤ (complexity g 1 : ℝ) := by
    exact_mod_cast (show N ≤ complexity g 1 by unfold complexity; omega)
  have hsmall : C/(complexity g 1 : ℝ) ≤ 1/2 :=
    (div_le_iff₀ hh).mpr (by linarith)
  have hQ := Analysis.extractionQ_pos_at_positive_saddle g 1 k hs x hh hk hx hroot
  have he := (hcoeff g (by omega) k).trans hsmall
  have hcl : extractionQ g 1 k / 2 ≤ realCoeff (iteratedDeriv 1 (Phi P g)) k := by
    have hh' : (1 : ℝ)/2 ≤ realCoeff (iteratedDeriv 1 (Phi P g)) k / extractionQ g 1 k := by
      linarith only [(abs_le.mp he).1]
    have hh'' := (le_div_iff₀ hQ).mp hh'
    nlinarith only [hh'']
  let Y := inverseY x
  let M := markedModel g 1 Y
  let σ := Real.sqrt ((complexity g 1 : ℝ)*euler Psi x)
  have hY := (inverseY_branch x ⟨hx.1.le,hx.2⟩).1
  have hxy := (inverseY_branch x ⟨hx.1.le,hx.2⟩).2
  have hM : 0 < M := markedModel_pos_parameter g 1 hs Y hY
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hh
    (mul_pos hx.1 (Analysis.Psi_deriv_pos_interior x ⟨hx.1.le,hx.2⟩)))
  have hF : 0 < markedF P g 1 x :=
    markedF_positive_cusp_weight P g 1 (by omega) hs x ⟨hx.1.le,hx.2⟩
  have hFup : markedF P g 1 x ≤ B*M := by
    simpa only [Y, M, hxy] using (hmodel g hs Y hY).2
  have hnorm := Analysis.extractionQ_standardized_normalizer_exact g 1 k x hh hk hx hroot
  change extractionQ g 1 k*x^k*σ = M/Real.pi*poissonCenter k*Real.sqrt (k : ℝ) at hnorm
  have hnum : M/(2*Real.pi*Real.exp 1) ≤
      σ*(realCoeff (iteratedDeriv 1 (Phi P g)) k*x^k) := by
    have hmul := mul_le_mul_of_nonneg_right hcl
      (mul_pos (pow_pos hx.1 k) hσ).le
    have hpc := mul_le_mul_of_nonneg_left (poisson_center_sqrt_lower k hk)
      (show 0 ≤ M/(2*Real.pi) by positivity)
    calc
      _ = (M/(2*Real.pi))*(1/Real.exp 1) := by ring
      _ ≤ (M/(2*Real.pi))*(poissonCenter k*Real.sqrt (k : ℝ)) := hpc
      _ = (extractionQ g 1 k*x^k*σ)/2 := by rw [hnorm]; ring
      _ ≤ _ := by nlinarith only [hmul]
  change d ≤ σ*(realCoeff (iteratedDeriv 1 (Phi P g)) k*x^k / markedF P g 1 x)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hF).mpr
  calc
    d*markedF P g 1 x ≤ d*(B*M) := mul_le_mul_of_nonneg_left hFup hd.le
    _ = M/(2*Real.pi*Real.exp 1) := by dsimp [d]; field_simp
    _ ≤ _ := hnum

end WP.V5.Stage1.ShortFS3
