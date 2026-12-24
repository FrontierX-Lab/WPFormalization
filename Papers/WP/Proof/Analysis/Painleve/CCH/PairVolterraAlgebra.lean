import Papers.WP.Proof.Analysis.Painleve.CCH.PairVolterraBounds

/-! Subtraction identities for the actual pair integrals. Integrability is
explicit here and is supplied by the separate continuity producers. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory

lemma pairKernelAverage_sub (k : ℂ → ℂ) (w : ℝ → ℝ) (A B : ℂ → ℂ) (z : ℂ)
    (hA : IntervalIntegrable (fun t : ℝ => (w t : ℂ) * k (((t : ℂ) - 1) * z) * A ((t : ℂ) * z)) volume 0 1)
    (hB : IntervalIntegrable (fun t : ℝ => (w t : ℂ) * k (((t : ℂ) - 1) * z) * B ((t : ℂ) * z)) volume 0 1) :
    pairKernelAverage k w (fun x => A x - B x) z =
      pairKernelAverage k w A z - pairKernelAverage k w B z := by
  unfold pairKernelAverage
  rw [← intervalIntegral.integral_sub hA hB]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  ring

lemma pairAnchorAverage_sub (ρ : ℝ) (k A₁ B₁ A₂ B₂ : ℂ → ℂ) (z : ℂ)
    (h₁ : IntervalIntegrable (fun t : ℝ => k ((ρ : ℂ) * (t : ℂ) - z) *
      ((Real.sqrt t : ℂ) * A₁ ((ρ : ℂ) * (t : ℂ)) + B₁ ((ρ : ℂ) * (t : ℂ)))) volume 0 1)
    (h₂ : IntervalIntegrable (fun t : ℝ => k ((ρ : ℂ) * (t : ℂ) - z) *
      ((Real.sqrt t : ℂ) * A₂ ((ρ : ℂ) * (t : ℂ)) + B₂ ((ρ : ℂ) * (t : ℂ)))) volume 0 1) :
    pairAnchorAverage ρ k (fun x => A₁ x - A₂ x) (fun x => B₁ x - B₂ x) z =
      pairAnchorAverage ρ k A₁ B₁ z - pairAnchorAverage ρ k A₂ B₂ z := by
  unfold pairAnchorAverage
  rw [← mul_sub, ← intervalIntegral.integral_sub h₁ h₂]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  ring

lemma pairAInput_sub (k A₁ A₂ : ℂ → ℂ) (z : ℂ)
    (h₁ : IntervalIntegrable (fun t : ℝ => (Real.sqrt t : ℂ) * k (((t : ℂ) - 1) * z) * A₁ ((t : ℂ) * z)) volume 0 1)
    (h₂ : IntervalIntegrable (fun t : ℝ => (Real.sqrt t : ℂ) * k (((t : ℂ) - 1) * z) * A₂ ((t : ℂ) * z)) volume 0 1) :
    pairAInput k A₁ z - pairAInput k A₂ z = pairAInput k (fun x => A₁ x - A₂ x) z := by
  unfold pairAInput
  rw [pairKernelAverage_sub k Real.sqrt A₁ A₂ z h₁ h₂]
  ring

lemma pairBInput_sub (ρ : ℝ) (k F A₁ B₁ A₂ B₂ : ℂ → ℂ) (z : ℂ)
    (hB₁ : IntervalIntegrable (fun t : ℝ => k (((t : ℂ) - 1) * z) * B₁ ((t : ℂ) * z)) volume 0 1)
    (hB₂ : IntervalIntegrable (fun t : ℝ => k (((t : ℂ) - 1) * z) * B₂ ((t : ℂ) * z)) volume 0 1)
    (h₁ : IntervalIntegrable (fun t : ℝ => k ((ρ : ℂ) * (t : ℂ) - z) *
      ((Real.sqrt t : ℂ) * A₁ ((ρ : ℂ) * (t : ℂ)) + B₁ ((ρ : ℂ) * (t : ℂ)))) volume 0 1)
    (h₂ : IntervalIntegrable (fun t : ℝ => k ((ρ : ℂ) * (t : ℂ) - z) *
      ((Real.sqrt t : ℂ) * A₂ ((ρ : ℂ) * (t : ℂ)) + B₂ ((ρ : ℂ) * (t : ℂ)))) volume 0 1) :
    pairBInput ρ k F A₁ B₁ z - pairBInput ρ k F A₂ B₂ z =
      pairBLinear ρ k (fun x => A₁ x - A₂ x) (fun x => B₁ x - B₂ x) z := by
  have hi₁ : IntervalIntegrable (fun t : ℝ => ((fun _ => (1 : ℝ)) t : ℂ) *
      k (((t : ℂ) - 1) * z) * B₁ ((t : ℂ) * z)) volume 0 1 := by simpa using hB₁
  have hi₂ : IntervalIntegrable (fun t : ℝ => ((fun _ => (1 : ℝ)) t : ℂ) *
      k (((t : ℂ) - 1) * z) * B₂ ((t : ℂ) * z)) volume 0 1 := by simpa using hB₂
  unfold pairBInput pairBLinear
  rw [pairKernelAverage_sub k (fun _ => 1) B₁ B₂ z hi₁ hi₂,
    pairAnchorAverage_sub ρ k A₁ B₁ A₂ B₂ z h₁ h₂]
  ring

end WP.Analysis.PainleveBorel
