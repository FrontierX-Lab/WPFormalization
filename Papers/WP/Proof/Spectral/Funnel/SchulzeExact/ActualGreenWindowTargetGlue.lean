import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenWindowRelativeTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.EulerNegativeParameter
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalPoleRankOneTrace

/-! All local windows use one actual reference parameter and the same
rank-one projection on each member of the original source family. -/

noncomputable section
set_option autoImplicit false

open Set Filter InnerProductSpace
open scoped NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

/-- Actual local end traces for the selected original windows give both
unchanged normalized zeta conclusions on the whole half-plane. -/
theorem schulze_targets_of_actual_window_end_traces (F : NormalSourceFamily)
    (hWindows : ∀ (w : ℝ), 1 < w → (w : ℂ) * (1 - (w : ℂ)) = -1 →
      ∀ (u : ∀ s : ℝ≥0, normalSourceHilbert literalNormalSourceFamily s),
        (∀ s, ‖u s‖ = 1) →
        (∀ s, normalSourcePoleProjection literalNormalSourceFamily s = rankOne ℂ (u s) (u s)) →
        ∀ s₀ : ℝ≥0, ∃ (S : Set ℝ≥0) (A B e m A₁ B₁ A₂ B₂ : ℝ),
          IsCompact S ∧ S ∈ 𝓝 s₀ ∧ 0 < B ∧ B < A ∧ 0 < e ∧ e < m ∧ m < 1 / 4 ∧
          ∃ P : ∀ s : S, ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂,
            ActualGreenWindowEndTrace S w A B e m A₁ B₁ A₂ B₂ P u) :
    JointNormalizedContinuityTarget ∧ FullSmallRegularizationTarget F := by
  classical
  have hF : F = literalNormalSourceFamily := Subsingleton.elim _ _
  subst F
  obtain ⟨w,hw,hwRef⟩ := negative_test_as_euler_point (0 : ℝ≥0)
  have hRef : (w : ℂ) * (1 - (w : ℂ)) = -1 := by
    simpa only [NNReal.coe_zero,add_zero,Complex.ofReal_one] using hwRef
  choose u hu hPole using exists_normal_source_pole_unit_vector literalNormalSourceFamily
  apply schulze_targets_of_local_literal_relative_regular_green_trace literalNormalSourceFamily w hw
  intro s₀
  obtain ⟨S,A,B,e,m,A₁,B₁,A₂,B₂,hS,hN,hB,hBA,he,hem,hm,P,hEnd⟩ :=
    hWindows w hw hRef u hu hPole s₀
  exact exists_actual_green_window_relative_trace s₀ S hS hN w hw hRef A B e m A₁ B₁ A₂ B₂
    hB hBA he hem hm P u (fun s _ => hu s) (fun s _ => hPole s) hEnd

end WP.V5.Spectral.SchulzeExact
