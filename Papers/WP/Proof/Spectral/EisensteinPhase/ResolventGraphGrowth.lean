import Papers.WP.Proof.Spectral.EisensteinPhase.NonrealResolventNorm
import Papers.WP.Proof.Spectral.EisensteinPhase.StripParameterBounds

/-! The nonreal resolvent bound controls both coordinates of its graph pair. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem negative_resolvent_pair_mem_graph (A : H →ₗ.[ℂ] H) (z : ℂ)
    (hRes : IsResolventAt A z) (F : H) :
    let W := -(partialResolvent A z F)
    (W, z • W - F) ∈ A.graph := by
  let W := -(partialResolvent A z F)
  obtain ⟨hD, hR⟩ := partialResolvent_right A z hRes (-F)
  have hW : W ∈ A.domain := by simpa only [map_neg, W] using hD
  have hEq : A ⟨W, hW⟩ - z • W = -F := by simpa only [map_neg, W] using hR
  exact A.mem_graph_iff.mpr ⟨⟨W, hW⟩, rfl, (sub_eq_iff_eq_add.mp hEq).trans (neg_add_eq_sub _ _)⟩

theorem negative_resolvent_pair_strip_bound (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (s : ℂ) (hs : 1 / 2 < s.re) (hs' : s.re ≤ 2)
    (hIm : 1 ≤ |s.im|) (hRes : IsResolventAt A (s * (1 - s)))
    (F : H) (K : ℝ) (hK : 0 ≤ K) (hF : ‖F‖ ≤ K * (1 + ‖s‖)) :
    let z := s * (1 - s)
    let W := -(partialResolvent A z F)
    ‖(W, z • W - F)‖ ≤ 3 * K * (1 + ‖s‖) ^ 3 / (s.re - 1 / 2) := by
  let z := s * (1 - s)
  let W := -(partialResolvent A z F)
  let d := s.re - 1 / 2
  let q := 1 + ‖s‖
  obtain ⟨hd, hd2, hq, hDz, hzNorm⟩ := middle_strip_parameter_bounds s hs hs' hIm
  have hzI : z.im ≠ 0 := by
    intro h
    change d ≤ |z.im| at hDz
    rw [h, abs_zero] at hDz
    exact (not_le_of_gt hd) hDz
  have hW : ‖W‖ ≤ K * q / d := by
    dsimp only [W]
    rw [norm_neg]
    calc
      _ ≤ ‖F‖ / |z.im| := actual_nonreal_partial_resolvent_norm_le A hA z hzI hRes F
      _ ≤ ‖F‖ / d := div_le_div_of_nonneg_left (norm_nonneg _) hd hDz
      _ ≤ _ := div_le_div_of_nonneg_right hF hd.le
  have hSecond : ‖z • W - F‖ ≤ q ^ 2 * (K * q / d) + K * q := by
    calc
      _ ≤ ‖z‖ * ‖W‖ + ‖F‖ := by simpa only [norm_smul] using norm_sub_le (z • W) F
      _ ≤ _ := add_le_add (mul_le_mul hzNorm hW (norm_nonneg _) (sq_nonneg _)) hF
  exact middle_strip_graph_component_bound K q d ‖W‖ ‖z • W - F‖ hK hq hd hd2 hW hSecond

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
