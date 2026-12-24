import Papers.WP.Proof.Spectral.Funnel.Energy.FermiLaplacian
import Papers.WP.Proof.Spectral.Funnel.Energy.HalfLineComparison

/-! Apply the half-line comparison and finite transformed derivative energy
to the actual period-one eigenfunction coefficient of (K.13). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification
open scoped UpperHalfPlane MatrixGroups

theorem conjugated_mode_contDiff_two (s : ℝ) (hs : 0 < s)
    (v : ℝ × ℝ → ℂ) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (m : ℤ) :
    ContDiff ℝ 2 (fun r => Real.sqrt (s * Real.cosh r) • actualRadialCoefficient v m r) := by
  have hWeight : ContDiff ℝ 2 (fun r => Real.sqrt (s * Real.cosh r)) :=
    (contDiff_const.mul Real.contDiff_cosh).sqrt (fun r => (mul_pos hs (Real.cosh_pos r)).ne')
  apply hWeight.smul
  have ha := contDiff_actualRadialCoefficient v (hv.of_le (by simp)) m
  have hD : deriv (actualRadialCoefficient v m) = actualRadialCoefficient (radialPartial v) m := by
    funext x
    exact (hasDerivAt_actualRadialCoefficient v (hv.of_le (by simp)) m x).deriv
  have hV : ContDiff ℝ 1 (radialPartial v) :=
    (hv.fderiv_right (by simp)).clm_apply contDiff_const
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, hD]
  exact ⟨ha.differentiable (by simp), by simp, contDiff_actualRadialCoefficient _ hV m⟩

/-- The genuine original Fourier mode, with the actual hyperbolic area
conjugation, has finite transformed derivative energy and the sharp
exponential estimate as soon as the square-integrable end is identified.
The L² input is the mode's actual square mass on this half-line. -/
theorem actual_eigenfunction_mode_halfLine
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1 / 4 - k ^ 2) u) (gamma : Γ)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (m : ℤ) (a : ℝ) :
    let s := translationLength (gamma : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s
    let b := fun r => Real.sqrt (s * Real.cosh r) • actualRadialCoefficient v m r
    IntegrableOn (fun r => ‖b r‖ ^ 2) (Ioi a) →
      IntegrableOn (fun r => ‖deriv b r‖ ^ 2) (Ioi a) ∧
      ∀ r ≥ a, ∀ t ≥ 0, ‖b (r + t)‖ ≤ Real.exp (-k * t) * ‖b r‖ := by
  dsimp only
  let s := translationLength (gamma : SL(2, ℝ))
  let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s
  let b := fun r => Real.sqrt (s * Real.cosh r) • actualRadialCoefficient v m r
  let C := 1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s ^ 2
  let q : ℝ → ℝ := fun r => k ^ 2 + C / Real.cosh r ^ 2
  intro hL2
  have hs : 0 < s := translationLength_pos _ hgamma
  have hb := conjugated_mode_contDiff_two s hs v
    (actual_fermi_pullback_contDiff Γ u _ hu (conjugator gamma hgamma) s hs) m
  have hb' : Differentiable ℝ (deriv b) := by
    change ContDiff ℝ 2 b at hb
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hb
    exact hb.2.2.differentiable (by simp)
  have hODE (r : ℝ) (_hr : a ≤ r) : deriv (deriv b) r = q r • b r := by
    have h := actual_eigenfunction_mode_K13 Γ u k hu gamma hgamma m r
    change -deriv (deriv b) r + q r • b r = 0 at h
    rw [add_comm, ← sub_eq_add_neg] at h
    exact (sub_eq_zero.mp h).symm
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hq (r : ℝ) (_hr : a ≤ r) : k ^ 2 ≤ q r ∧ q r ≤ k ^ 2 + C := by
    have hcosh : 1 ≤ Real.cosh r ^ 2 := by nlinarith [Real.one_le_cosh r]
    refine ⟨le_add_of_nonneg_right (div_nonneg hC (sq_nonneg _)), ?_⟩
    apply add_le_add le_rfl
    apply (div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos r))).mpr
    exact le_mul_of_one_le_right hC hcosh
  refine ⟨halfLine_mode_derivative_energy b q a k (k ^ 2 + C) hk (by positivity)
    (hb.differentiable (by norm_num)) hb' hq hODE hL2, ?_⟩
  intro r hr t ht
  have h := halfLine_mode_exponential_decay b q a k hk (hb.differentiable (by norm_num)) hb'
    (fun r hr => (hq r hr).1) hODE hL2 r hr (r + t) (by linarith)
  simpa only [add_sub_cancel_left] using h

end WP.V5.Spectral.FunnelModes
