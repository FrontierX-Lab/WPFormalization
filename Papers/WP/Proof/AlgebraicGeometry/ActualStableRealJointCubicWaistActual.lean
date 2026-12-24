import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistVanish
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendGap

/-! The unmodified annulus, the geometric cut value and the genus-three DVV row. -/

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


set_option maxHeartbeats 2600000 in
-- Use the geometric limit itself, with the full family of actual patch lists and height cutoffs.
theorem actual_annular_vanishing :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 2 ∧ R ≤ ShortExit.bound ∧
      ∃ K : Drop.MeasuredCut (g := 3) (n := 1) H 0 (R ^ 2 / 2),
        (∃ S, K.FullBand S) ∧ ∃ U, K.HeightBound U ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (K.bandReading U ε) (𝓝[>] 0) (𝓝 0) ∧
          ∀ S : K.PatchList, K.FullBand S → ∀ k : ℝ → ℕ,
            Tendsto (fun δ => K.ringReading S (k δ) ε δ) (𝓝[>] 0) (𝓝 0) ∧
            Tendsto (fun δ => K.powerReading S (k δ) ε δ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R,hr,h₁,h₂,K,hK,_,hN,_,hS,U,hU,h⟩ := actual_band
  refine ⟨R,hr,h₁,h₂,K,hS,U,hU,fun ε he => ?_⟩
  have hb := K.waist_band_vanishes hK hN U hU ε
  refine ⟨hb,fun S hF k => ?_⟩
  obtain ⟨hs,hp⟩ := (h ε he).2.2 S hF k
  constructor
  · simpa only [Pi.add_apply,sub_add_cancel,zero_add,zero_div,mul_div_cancel_left₀ _
      (by norm_num : (2 : ℝ) ≠ 0)] using (hs.add hb).div_const 2
  · simpa only [Pi.add_apply,sub_add_cancel,zero_add,zero_div,mul_div_cancel_left₀ _
      (by norm_num : (2 : ℝ) ≠ 0)] using (hp.add hb).div_const 2

theorem geometric_cut_763 : cut geometricPsi 5 [7,6,3] 2 = 251 / 371589120 := by
  obtain ⟨_,_,_,_,K,hK,_,hN,_,_,U,hU,h⟩ := actual_band
  have h₁ := tendsto_nhds_unique (h 1 zero_lt_one).1 (K.waist_band_vanishes hK hN U hU 1)
  have h₂ := (mul_eq_zero.mp h₁).resolve_left (by norm_num)
  have hz := (mul_eq_zero.mp h₂).resolve_right (by positivity)
  linarith only [hz]

theorem geometric_four_four : FourFour := cut_four_four.mp geometric_cut_763

theorem geometric_dvv_three (pivot : ℕ) (d : List ℤ)
    (h₀ : ∀ k ∈ d, 0 ≤ k) (hc : 2 ≤ complexity 3 (d.length + 1)) :
    weighted geometricPsi 3 ((pivot : ℤ) :: d) = dvvRHS geometricPsi 3 pivot d :=
  dvv_of_pivot geometric_four_four pivot d h₀ hc

theorem geometric_volume_three {n : ℕ} (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure 3 n L Set.univ).toReal = boundaryValue 3 n L :=
  volume_of_pivot geometric_four_four L hL

theorem geometric_dvv_remaining :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
      NineRemaining ∧ Separated := by
  rw [dvv_cut, and_iff_right geometric_cut_763]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
