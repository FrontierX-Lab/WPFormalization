import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendRing

/-! Compare the two one-curvature densities on the same shrinking physical annulus. -/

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


set_option maxHeartbeats 2000000 in
-- Each phase cover allows an arbitrary inner barrier index depending on the radius.
theorem actual_annulus :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 2 ∧ R ≤ ShortExit.bound ∧
      ∃ K : Drop.MeasuredCut (g := 3) (n := 1) H 0 (R ^ 2 / 2),
        ActualReflection (stable_succ (g := 3) (n := 1) H) K.J ∧
        K.atlas.Transverse (stable_succ (g := 3) (n := 1) H) ∧
        GoodPotential (stable_succ (g := 3) (n := 1) H) K.N ∧
        K.commonSweeps ∧ (∃ S, K.FullBand S) ∧
        ∀ S : K.PatchList, K.FullBand S → K.sharedRead S ∧
          ∀ ε : ℝ, 0 < ε → ∀ k : ℝ → ℕ,
            Tendsto (fun δ => K.ringReading S (k δ) ε δ) (𝓝[>] 0)
              (𝓝 ((251 / 107520 - 3456 * cut geometricPsi 5 [7,6,3] 2) * (B ^ 6 / 288))) ∧
            (Tendsto (fun δ => K.ringReading S (k δ) ε δ) (𝓝[>] 0) (𝓝 0) ↔ FourFour) := by
  let R := min (min (1 / 2 : ℝ) ShortExit.bound) (turnRadius / 2)
  have hr : 0 < R := lt_min (lt_min (by norm_num) ShortExit.bound_pos) (half_pos turnRadius_pos)
  have h₁ : R ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : R ≤ ShortExit.bound := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : R ≤ turnRadius / 2 := min_le_right _ _
  have he : R ^ 2 / 2 ≤ (turnRadius / 2) ^ 2 / 2 := by gcongr
  obtain ⟨K,hK,hT,hN,hc,hd⟩ := coupled (g := 3) (n := 1) H (by decide) 0
    (show 0 < R ^ 2 / 2 by positivity) he
  refine ⟨R,hr,h₁,h₂,K,hK,hT,hN,hc,K.full_band hK,fun S hS =>
    ⟨hd S hS,fun ε hε k => ?_⟩⟩
  have h := K.ring_reading S (hd S hS) hε k
  rw [square_gap K hr h₁ h₂ ε] at h
  refine ⟨by rwa [← Sixteen.residual_cut],?_⟩
  rw [← weighted_iff]
  constructor
  · intro ht
    exact (mul_eq_zero.mp (tendsto_nhds_unique h ht)).resolve_right (by positivity)
  intro hz
  rwa [hz,zero_mul] at h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
