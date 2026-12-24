import Papers.WP.Proof.HigherOrder.V5SourceActualFourierTail
import Papers.WP.Proof.Volumes.MarkedFourierIntegralTail

set_option maxHeartbeats 1200000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

/-- Exact support identity permits a smaller cutoff on the SAME finite source.
Only the standard deviation is identified; unit centering has modulus one. -/
lemma actual_source_cutoff_tail_identity (P : PsiTheory) (g p k : ℕ) (x σ T : ℝ)
    (hσ : σ=Real.sqrt ((complexity g p:ℝ)*euler Psi x)) :
    (∫ t : ℝ in {t : ℝ | T < |t| ∧ |t| ≤ Real.pi*σ},
      ‖sourceCentered (sourceMarkedFunction P g p) x σ k ((t:ℂ)*Complex.I)‖) =
      ∫ t : ℝ in (Icc (-T) T)ᶜ, ‖scaledMarkedFourier P g p x t‖ := by
  have hid : (fun t : ℝ => ‖scaledMarkedFourier P g p x t‖) =
      (Icc (-(Real.pi*σ)) (Real.pi*σ)).indicator
        (fun t : ℝ => ‖sourceCentered (sourceMarkedFunction P g p) x σ k ((t:ℂ)*Complex.I)‖) := by
    funext t
    rw [scaledMarkedFourier,scaledCenteredFourier_norm,←hσ]
    simp only [source_centered_norm_fourier]
  have hset : {t : ℝ | T < |t| ∧ |t| ≤ Real.pi*σ} =
      (Icc (-T) T)ᶜ ∩ Icc (-(Real.pi*σ)) (Real.pi*σ) := by
    ext t
    simp only [mem_ofPred_eq,mem_inter_iff,mem_compl_iff,mem_Icc,←abs_le,not_le]
  rw [hid,setIntegral_indicator measurableSet_Icc,hset]

lemma marked_source_finite_factor_real (P : PsiTheory) (p : ℕ) (L : ℕ → ℂ → ℂ)
    (hLr : ∀ s Y, Y ∈ Icc (0:ℝ) y₀ → L s Y=(markedCoefficient P p s Y:ℂ))
    (h : ℝ) (J : ℕ) (Y : ℝ) (hY : Y ∈ Icc (0:ℝ) y₀) :
    finiteMarkedFactor L h J Y=(realFiniteMarkedFactor P p h J Y:ℂ) := by
  simp only [finiteMarkedFactor,realFiniteMarkedFactor,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_pow]
  exact Finset.sum_congr rfl (fun s _hs => by rw [hLr s Y hY])

lemma marked_source_factor_norm_upper (z : ℂ) (hnear : ‖z-1‖ ≤ 1) : ‖z‖ ≤ 2 := by
  calc
    _ = ‖(z-1)+1‖ := by congr 1;ring
    _ ≤ ‖z-1‖+‖(1:ℂ)‖ := norm_add_le _ _
    _ ≤ 2 := by rw [norm_one];linarith only [hnear]

end WP.HigherOrder.V5
