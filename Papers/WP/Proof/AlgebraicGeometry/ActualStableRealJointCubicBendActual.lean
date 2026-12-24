import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendGap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeQuinticDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticComplete

/-! Realize the one-curvature test on the physical genus-three family in the original interface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Descendant Physical Physical.Weak Drop.MeasuredCut Quintic
open Filter
open scoped _root_.Topology

local notation "H" => (by decide : 2 < 2 * 3 + (0 + 1))
local notation "N" => (0 : Fin 1 → ℝ)
local notation "B" => 2 * Real.pi ^ 2

open ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Physical.Boundary

theorem dvv_cut :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
      cut geometricPsi 5 [7,6,3] 2 = 251 / 371589120 ∧ NineRemaining ∧ Separated := by
  rw [actual_dvv_iff_from_five,from_five_iff_degree,degree_iff_four_four,cut_four_four]

set_option maxHeartbeats 2000000 in
-- Produce all geometric data before quantifying over the compact localization.
theorem actual_shell :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 2 ∧ R ≤ ShortExit.bound ∧
      ∃ K : Drop.MeasuredCut (g := 3) (n := 1) H 0 (R ^ 2 / 2),
        ActualReflection (stable_succ (g := 3) (n := 1) H) K.J ∧
        K.atlas.Transverse (stable_succ (g := 3) (n := 1) H) ∧
        GoodPotential (stable_succ (g := 3) (n := 1) H) K.N ∧
        K.commonSweeps ∧
        (∀ᶠ s in 𝓝[>] (0 : ℝ), readsMass (K.singleBend (deriv (rise s))) (K.shellValue s)) ∧
        ∀ ε : ℝ,
          Tendsto (fun s => K.shellValue s - K.capSquareIntegral ε) (𝓝[>] 0)
            (𝓝 ((251 / 107520 - 3456 * cut geometricPsi 5 [7,6,3] 2) * (B ^ 6 / 288))) ∧
          (Tendsto K.shellValue (𝓝[>] 0) (𝓝 (K.capSquareIntegral ε)) ↔ FourFour) := by
  let R := min (min (1 / 2 : ℝ) ShortExit.bound) (turnRadius / 2)
  have hr : 0 < R := lt_min (lt_min (by norm_num) ShortExit.bound_pos) (half_pos turnRadius_pos)
  have h₁ : R ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : R ≤ ShortExit.bound := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : R ≤ turnRadius / 2 := min_le_right _ _
  have he : R ^ 2 / 2 ≤ (turnRadius / 2) ^ 2 / 2 := by gcongr
  obtain ⟨K,hK,hT,hN,hc⟩ := common_sweeps (g := 3) (n := 1) H (by decide) 0
    (show 0 < R ^ 2 / 2 by positivity) he
  exact ⟨R,hr,h₁,h₂,K,hK,hT,hN,hc,(K.single_shell hc (by decide)).1,fun ε =>
    ⟨shell_cut K hc hr h₁ h₂ ε,(shell_iff_cut K hc hr h₁ h₂ ε).trans cut_four_four⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
