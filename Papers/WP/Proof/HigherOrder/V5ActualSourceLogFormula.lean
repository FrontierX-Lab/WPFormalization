import Papers.WP.Proof.Analysis.NormalizedComplexExtension
import Papers.WP.Proof.Volumes.ExtractionAmplitude
import Papers.WP.Proof.Volumes.ExtractionPhasePhysical
import Papers.WP.Proof.Volumes.CriticalModelLens

set_option maxHeartbeats 1400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter
open scoped Topology

/-- The literal logarithmic action, with the original Z=A*a*r^(3/2). -/
lemma extractionS_actual_log_ratios (Y : ℝ) (hY : Y ∈ Ico (0:ℝ) y₀) :
    extractionS (XR Y) = -Real.log (A Y/A 0)-Real.log (a Y)-
      (3/2:ℝ)*Real.log (r Y/r 0) := by
  have h0 : (0:ℝ) ∈ Ico (0:ℝ) y₀ := ⟨le_rfl,y₀_pos⟩
  have hA0 := WP.Analysis.marked_A_pos 0 ⟨le_rfl,y₀_pos.le⟩
  have hAY := WP.Analysis.marked_A_pos Y ⟨hY.1,hY.2.le⟩
  have haY := a_pos Y hY
  have hr0 := r_pos 0 h0
  have hrY := r_pos Y hY
  have hZ0 := WP.Analysis.marked_Z_pos 0 h0
  have hZY := WP.Analysis.marked_Z_pos Y hY
  unfold extractionS
  rw [WP.Analysis.inverseY_eq_of_root (XR Y) Y hY.2.le rfl,Real.log_div hZ0.ne' hZY.ne']
  unfold Z
  simp only [Real.rpow_eq_pow]
  have ha0 : 0 < a 0 := by rw [a_zero];norm_num
  rw [Real.log_mul (mul_pos hA0 ha0).ne' (Real.rpow_pos_of_pos hr0 _).ne',
    Real.log_mul (mul_pos hAY haY).ne' (Real.rpow_pos_of_pos hrY _).ne',
    Real.log_mul hA0.ne' ha0.ne',Real.log_mul hAY.ne' haY.ne',
    Real.log_rpow hr0,Real.log_rpow hrY,Real.log_div hAY.ne' hA0.ne',
    Real.log_div hrY.ne' hr0.ne',a_zero,Real.log_one]
  ring

def kernelSourcePhase (P : PsiTheory) (R Ah : ℂ → ℂ) (z : ℂ) : ℂ :=
  -Complex.log (Ah (PositiveConvolution.planarInverse P z)/(A 0:ℂ))-
    Complex.log (deriv X (PositiveConvolution.planarInverse P z))-
    (3/2:ℂ)*Complex.log (R (PositiveConvolution.planarInverse P z)/(r 0:ℂ))

def kernelSourceAmplitude (P : PsiTheory) (p : ℕ) (R Q Ah : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (((p:ℝ)/2:ℂ)*Complex.log (R (PositiveConvolution.planarInverse P z)/(r 0:ℂ))+
    (1/2:ℂ)*Complex.log (Ah (PositiveConvolution.planarInverse P z)*Q (PositiveConvolution.planarInverse P z)/
      ((A 0*Theta 0:ℝ):ℂ)))

lemma kernel_source_phase_physical (P : PsiTheory) (R Ah : ℂ → ℂ)
    (hRr : ∀ Y ∈ Ico (0:ℝ) y₀, R Y = (r Y:ℂ))
    (hAr : ∀ Y ∈ Ico (0:ℝ) y₀, Ah Y = (A Y:ℂ))
    (x : ℝ) (hx : x ∈ Ico (0:ℝ) xCritical) :
    kernelSourcePhase P R Ah x = (extractionS x:ℂ) := by
  have hY := inverseY_branch x hx
  have hA0 := WP.Analysis.marked_A_pos 0 ⟨le_rfl,y₀_pos.le⟩
  have hAY := WP.Analysis.marked_A_pos (inverseY x) ⟨hY.1.1,hY.1.2.le⟩
  have haY := a_pos (inverseY x) hY.1
  have hr0 := r_pos 0 ⟨le_rfl,y₀_pos⟩
  have hrY := r_pos (inverseY x) hY.1
  unfold kernelSourcePhase
  rw [PositiveConvolution.planarInverse_ofReal P x hx,hRr _ hY.1,hAr _ hY.1,derivX_ofReal,
    ←Complex.ofReal_div,←Complex.ofReal_div,
    ←Complex.ofReal_log (div_pos hAY hA0).le,←Complex.ofReal_log haY.le,
    ←Complex.ofReal_log (div_pos hrY hr0).le]
  have he := extractionS_actual_log_ratios (inverseY x) hY.1
  rw [hY.2] at he
  rw [he]
  push_cast
  ring

lemma kernel_source_amplitude_physical (P : PsiTheory) (p : ℕ) (R Q Ah : ℂ → ℂ)
    (hRr : ∀ Y ∈ Ico (0:ℝ) y₀, R Y = (r Y:ℂ))
    (hQr : ∀ Y ∈ Ico (0:ℝ) y₀, Q Y = (Theta Y:ℂ))
    (hAr : ∀ Y ∈ Ico (0:ℝ) y₀, Ah Y = (A Y:ℂ))
    (x : ℝ) (hx : x ∈ Ico (0:ℝ) xCritical) :
    kernelSourceAmplitude P p R Q Ah x = (extractionB p x:ℂ) := by
  have hY := inverseY_branch x hx
  have hr0 := r_pos 0 ⟨le_rfl,y₀_pos⟩
  have hrY := r_pos (inverseY x) hY.1
  have hA0 := WP.Analysis.marked_A_pos 0 ⟨le_rfl,y₀_pos.le⟩
  have hT0 := WP.Analysis.marked_Theta_pos 0 ⟨le_rfl,y₀_pos.le⟩
  have hAY := WP.Analysis.marked_A_pos (inverseY x) ⟨hY.1.1,hY.1.2.le⟩
  have hTY := WP.Analysis.marked_Theta_pos (inverseY x) ⟨hY.1.1,hY.1.2.le⟩
  unfold kernelSourceAmplitude
  rw [PositiveConvolution.planarInverse_ofReal P x hx,hRr _ hY.1,hQr _ hY.1,hAr _ hY.1,
    ←Complex.ofReal_div,←Complex.ofReal_mul,←Complex.ofReal_div,
    ←Complex.ofReal_log (div_pos hrY hr0).le,
    ←Complex.ofReal_log (div_pos (mul_pos hAY hTY) (mul_pos hA0 hT0)).le]
  have he : (((p:ℝ)/2:ℂ)*(Real.log (r (inverseY x)/r 0):ℂ)+
      (1/2:ℂ)*(Real.log (A (inverseY x)*Theta (inverseY x)/(A 0*Theta 0)):ℂ)) =
      ((((p:ℝ)/2)*Real.log (r (inverseY x)/r 0)+(1/2:ℝ)*
        Real.log (A (inverseY x)*Theta (inverseY x)/(A 0*Theta 0)):ℝ):ℂ) := by
    push_cast
    ring
  rw [he,←Complex.ofReal_exp,WP.Analysis.positive_amplitude_ratio_log _ _ _ _ _ hrY hr0
    (mul_pos hAY hTY) (mul_pos hA0 hT0)]
  rfl

lemma kernel_source_amplitude_nonzero (P : PsiTheory) (p : ℕ) (R Q Ah : ℂ → ℂ) (z : ℂ) :
    kernelSourceAmplitude P p R Q Ah z ≠ 0 := Complex.exp_ne_zero _

end WP.HigherOrder.V5
