import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeReduced
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeBandLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendAnnulus

/-! On the actual genus-three witness compare the original annular defect to two scalar tests. -/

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
-- No estimates for chart speeds are inputs to this comparison.
theorem actual_band :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 2 ∧ R ≤ ShortExit.bound ∧
      ∃ K : Drop.MeasuredCut (g := 3) (n := 1) H 0 (R ^ 2 / 2),
        ActualReflection (stable_succ (g := 3) (n := 1) H) K.J ∧
        K.atlas.Transverse (stable_succ (g := 3) (n := 1) H) ∧
        GoodPotential (stable_succ (g := 3) (n := 1) H) K.N ∧
        K.commonSweeps ∧ (∃ S, K.FullBand S) ∧
        ∃ U, K.HeightBound U ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (K.bandReading U ε) (𝓝[>] 0)
            (𝓝 (2 * ((251 / 107520 - 3456 * cut geometricPsi 5 [7,6,3] 2) * (B ^ 6 / 288)))) ∧
          (Tendsto (K.bandReading U ε) (𝓝[>] 0) (𝓝 0) ↔ FourFour) ∧
          ∀ S : K.PatchList, K.FullBand S → ∀ k : ℝ → ℕ,
            Tendsto (fun δ => 2 * K.ringReading S (k δ) ε δ - K.bandReading U ε δ)
              (𝓝[>] 0) (𝓝 0) ∧
            Tendsto (fun δ => 2 * K.powerReading S (k δ) ε δ - K.bandReading U ε δ)
              (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R,hr,h₁,h₂,K,hK,hT,hN,hc,hS,hd⟩ := actual_annulus
  obtain ⟨U,hU⟩ := K.height_bound_exists hN
  refine ⟨R,hr,h₁,h₂,K,hK,hT,hN,hc,hS,U,hU,fun ε he => ?_⟩
  have h := K.band_reading U hN hU hc ε
  have ht := h
  rw [square_gap K hr h₁ h₂ ε] at ht
  refine ⟨by rwa [← Sixteen.residual_cut],?_,?_⟩
  · rw [← weighted_iff]
    constructor
    · intro hz
      have hz' := (mul_eq_zero.mp (tendsto_nhds_unique ht hz)).resolve_left (by norm_num)
      exact (mul_eq_zero.mp hz').resolve_right (by positivity)
    intro hz
    rwa [hz,zero_mul,mul_zero] at ht
  intro S hs k
  have hA := K.ring_reading S (hd S hs).1 he k
  have hB := K.power_reading S hK hT hs (hd S hs).1 he k
  exact ⟨by simpa only [sub_self] using (hA.const_mul 2).sub h,
    by simpa only [sub_self] using (hB.const_mul 2).sub h⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
