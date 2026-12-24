import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeCutoffWindows
import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeInitialIntegral
/-! Actual integrability and literal support identities justify the full
Lebesgue cutoff integral sandwich. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeScalarProof
open Set Filter Real MeasureTheory WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof
open scoped Topology

lemma actual_cutoff_integral_sandwich (χ:ℝ→ℝ) (hχ:IsMomentCutoff χ) (b c C:ℝ) (hb:0 < b)
    (hLower:∀y:ℝ,0 ≤ y → c/(1+y) ≤ edgeProfile y)
    (hUpper:∀y:ℝ,0 ≤ y → edgeProfile y ≤ C/(1+y)) :
    (∫y:ℝ in Icc 0 (c/b-1),edgeProfile y) ≤ (∫y:ℝ in Ici 0,modelMeanIntegrand χ b y) ∧
    (∫y:ℝ in Ici 0,modelMeanIntegrand χ b y) ≤ (∫y:ℝ in Icc 0 (2*C/b-1),edgeProfile y) := by
  have hInt := actual_modelMeanIntegrand_integrable χ hχ b C hb hUpper
  have hn : 0 ≤ᵐ[volume.restrict (Ici (0:ℝ))] modelMeanIntegrand χ b :=
    (ae_restrict_mem measurableSet_Ici).mono (fun y hy => (modelMeanIntegrand_bounds χ hχ b y hy).1)
  constructor
  · calc
      _ = ∫y:ℝ in Icc 0 (c/b-1),modelMeanIntegrand χ b y :=
        setIntegral_congr_fun measurableSet_Icc (fun y hy => (modelMeanIntegrand_eq_below χ hχ b c hb hLower y hy.1 hy.2).symm)
      _ ≤ _ := setIntegral_mono_set hInt hn (Eventually.of_forall (fun _ hy => hy.1))
  · have he : (∫y:ℝ in Ici 0,modelMeanIntegrand χ b y)=∫y:ℝ in Icc 0 (2*C/b-1),modelMeanIntegrand χ b y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
      intro y hy
      have hnot : ¬y ≤ 2*C/b-1 := fun h => hy.2 ⟨hy.1,h⟩
      exact modelMeanIntegrand_zero_above χ hχ b C hb hUpper y hy.1 (lt_of_not_ge hnot).le
    rw [he]
    exact setIntegral_mono_on (hInt.mono_set Icc_subset_Ici_self)
      ((edgeProfile_continuousOn.mono Icc_subset_Ici_self).integrableOn_Icc)
      measurableSet_Icc (fun y hy => (modelMeanIntegrand_bounds χ hχ b y hy.1).2)

end WP.V5.Spectral.HeckeScalarProof
