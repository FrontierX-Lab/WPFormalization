import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeProfileComparability
/-! The literal cutoff integrand has bounded actual support and is
integrable before any integral comparison is made. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeScalarProof
open Set Filter Real MeasureTheory WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof
open scoped Topology

def modelMeanIntegrand (χ:ℝ→ℝ) (b y:ℝ) : ℝ := edgeProfile y*χ (edgeProfile y/b)

lemma modelMeanIntegrand_bounds (χ:ℝ→ℝ) (hχ:IsMomentCutoff χ) (b y:ℝ) (hy:0 ≤ y) :
    0 ≤ modelMeanIntegrand χ b y ∧ modelMeanIntegrand χ b y ≤ edgeProfile y := by
  have hp := (edgeProfile_bounds y hy).1
  have hc := hχ.2.1 (edgeProfile y/b)
  unfold modelMeanIntegrand
  exact ⟨mul_nonneg hp.le hc.1,by simpa only [mul_one] using mul_le_mul_of_nonneg_left hc.2 hp.le⟩

lemma modelMeanIntegrand_continuousOn (χ:ℝ→ℝ) (hχ:IsMomentCutoff χ) (b:ℝ) :
    ContinuousOn (modelMeanIntegrand χ b) (Ici 0) :=
  edgeProfile_continuousOn.mul (hχ.1.continuous.comp_continuousOn (edgeProfile_continuousOn.div_const b))

lemma modelMeanIntegrand_zero_above (χ:ℝ→ℝ) (hχ:IsMomentCutoff χ) (b C:ℝ) (hb:0 < b)
    (hUpper:∀y:ℝ,0 ≤ y → edgeProfile y ≤ C/(1+y))
    (y:ℝ) (hy:0 ≤ y) (hR:2*C/b-1 ≤ y) : modelMeanIntegrand χ b y=0 := by
  have hden : 0 < 1+y := by linarith
  have hCross : 2*C ≤ b*(1+y) := by
    have hh := (div_le_iff₀ hb).mp (show 2*C/b ≤ 1+y by linarith)
    nlinarith
  have hf : edgeProfile y ≤ b/2 := (hUpper y hy).trans ((div_le_iff₀ hden).mpr (by linarith))
  have hχ0 := hχ.2.2.1 (edgeProfile y/b) ((div_le_iff₀ hb).mpr (by linarith))
  simp only [modelMeanIntegrand,hχ0,mul_zero]

lemma modelMeanIntegrand_eq_below (χ:ℝ→ℝ) (hχ:IsMomentCutoff χ) (b c:ℝ) (hb:0 < b)
    (hLower:∀y:ℝ,0 ≤ y → c/(1+y) ≤ edgeProfile y)
    (y:ℝ) (hy:0 ≤ y) (hL:y ≤ c/b-1) : modelMeanIntegrand χ b y=edgeProfile y := by
  have hden : 0 < 1+y := by linarith
  have hCross : b*(1+y) ≤ c := by
    have hh := (le_div_iff₀ hb).mp (show 1+y ≤ c/b by linarith)
    nlinarith
  have hf : b ≤ edgeProfile y := ((le_div_iff₀ hden).mpr hCross).trans (hLower y hy)
  have hχ1 := hχ.2.2.2 (edgeProfile y/b) ((le_div_iff₀ hb).mpr (by simpa only [one_mul] using hf))
  simp only [modelMeanIntegrand,hχ1,mul_one]

lemma actual_modelMeanIntegrand_integrable (χ:ℝ→ℝ) (hχ:IsMomentCutoff χ) (b C:ℝ)
    (hb:0 < b) (hUpper:∀y:ℝ,0 ≤ y → edgeProfile y ≤ C/(1+y)) :
    IntegrableOn (modelMeanIntegrand χ b) (Ici 0) := by
  let A := 2*C/b+1
  have hAI : IntegrableOn (modelMeanIntegrand χ b) (Icc 0 A) :=
    ((modelMeanIntegrand_continuousOn χ hχ b).mono Icc_subset_Ici_self).integrableOn_Icc
  apply hAI.of_forall_sdiff_eq_zero measurableSet_Ici
  intro y hy
  have hnot : ¬y ≤ A := fun h => hy.2 ⟨hy.1,h⟩
  have hA : A < y := lt_of_not_ge hnot
  exact modelMeanIntegrand_zero_above χ hχ b C hb hUpper y hy.1 (by dsimp [A] at hA;linarith)

end WP.V5.Spectral.HeckeScalarProof
