import Papers.WP.Proof.Tight.JointTightActual

/-! Appendix H.1, with the paper's half-scale and the removable value at zero. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightPaper

open Set External
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments PositiveConvolution BoundaryConvolution TightUnmarked

def varrho (Y : ℝ) : ℝ := Real.sqrt (r Y / (2 * Real.pi ^ 2))

def S (t : ℝ) : ℝ := if t = 0 then 1 else Real.sinh t / t

theorem scale (Y : ℝ) (hY : Y ∈ Ico 0 y₀) : tightParameterScale Y = 2 * varrho Y := by
  have h := tightParameterScale_pos Y hY
  unfold varrho
  rw [← tightParameterScale_square Y hY,
    show tightParameterScale Y ^ 2 / 4 = (tightParameterScale Y / 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

theorem profile (t : ℝ) : boundaryFactor 0 t = S (t / 2) := by
  rw [(boundary_factor_endpoints t).1]
  simp [S]

theorem scaled_profile (Y : ℝ) (hY : Y ∈ Ico 0 y₀) (L : ℝ) :
    boundaryFactor 0 (tightParameterScale Y * L) = S (varrho Y * L) := by
  rw [profile, scale Y hY]
  congr 1
  ring

theorem insertion (g p : ℕ) (hs : Stable g p) (Y : ℝ) (hY : Y ∈ Ico 0 y₀)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    tightGeneratingFunction jointTightRegions g p L (XR Y) =
      ∑ d ∈ degreeTuples g p, shifted jointTheory g (List.ofFn d) Y *
        ∏ i, L i ^ (2 * d i) / ((2 * Real.pi ^ 2) ^ d i * ((2 * d i + 1).factorial : ℝ)) :=
  TightActual.insertion g p hs Y hY L hL

theorem bounds (g p : ℕ) (hs : Stable g p) (Y : ℝ) (hY : Y ∈ Ico 0 y₀)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    1 ≤ tightGeneratingFunction jointTightRegions g p L (XR Y) / markedF jointTheory g p (XR Y) ∧
    tightGeneratingFunction jointTightRegions g p L (XR Y) / markedF jointTheory g p (XR Y) ≤
      ∏ i, S (varrho Y * L i) := by
  simpa only [scaled_profile Y hY] using TightActual.marked_bounds g p hs Y hY L hL

theorem uniform (p : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, 1 ≤ g → Stable g p → ∀ Y ∈ Ico 0 y₀, ∀ L : Fin p → ℝ,
      (∀ i, 0 ≤ L i) → (∀ i, varrho Y * L i ≤ B) →
      |tightGeneratingFunction jointTightRegions g p L (XR Y) / (markedF jointTheory g p (XR Y) *
        ∏ i, S (varrho Y * L i)) - 1| ≤ C / (g : ℝ) := by
  obtain ⟨C, hC, h⟩ := TightActual.marked_uniform p (2 * B) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro g hg hs Y hY L hL hb
  have ht (i) : tightParameterScale Y * L i ≤ 2 * B := by
    rw [scale Y hY, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb i) (by norm_num)
  simpa only [scaled_profile Y hY] using h g hg hs Y hY L hL ht

theorem positive (g p : ℕ) (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    ∃ R : ℂ → ℂ,
      (∀ x ∈ Ico 0 xCritical, (tightGeneratingFunction jointTightRegions g p L x : ℂ) =
        universalV jointTheory x ^ complexity g p * R x) ∧
      (∀ j, 0 ≤ realCoeff R j ∧ (WP.coeff R j).im = 0) ∧
      (∀ z : ℂ, ‖z‖ < xCritical → HasSum (fun j => WP.coeff R j * z ^ j) (R z)) ∧
      (∀ x ∈ Ico 0 xCritical,
        HasSum (fun k : ℕ => tightVolume jointTightRegions g p k L (fun _ => 0) /
          ((2 * Real.pi ^ 2) ^ (dimension g p + k) * (k.factorial : ℝ)) * x ^ k)
          (tightGeneratingFunction jointTightRegions g p L x)) :=
  ⟨stableFactor jointTheory g p L, TightActual.positive_factor g p hs L hL,
    TightActual.positive_coefficients g p hs L, TightActual.positive_taylor g p L,
    joint_tight_series_convergence g p hs L hL⟩

end WP.V5.GenuineChildCut.TightPaper
end
