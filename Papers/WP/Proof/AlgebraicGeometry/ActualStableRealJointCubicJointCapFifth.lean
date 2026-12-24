import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapDouble
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapLimit

/-! The genus-five moment limit as the actual mixed curvature integral. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology


open ComplexEtale Pieces Drop WP.Geometry.Cohomology WP.External.TopPairing
open Collision (stable_succ)

attribute [local instance] finiteType
local notation "h₀" => (by decide : 2 < 2 * 5 + 2)
local notation "h₁" => stable_succ h₀
local notation "h₂" => stable_succ h₁
local notation "R₂" => arrows h₁
local notation "U₂" => cover h₁
local notation "i₂" l:max => ((U₂).piece l).target
local notation "ω₂" l:max => ((U₂).normalized R₂ l).realWeight
local notation "τ" => Equiv.swap (0 : Fin 4) 1

theorem fifth_cap_limit {a : ℝ} (L : MeasuredCut h₁ 2 a) (ε δ : ℝ) :
    Tendsto (fun s => boxMoment (boundaryValue 5 2) (Embedding.refl _)
      (fun _ => 1) ![s,s ^ 2]) (𝓝[>] 0)
      (𝓝 (4 * ∑ l, ∫ y, (ω₂ l) y * fixedVolume (L.N.metrics.curvature 0 (i₂ l) y)
        ((movedClosed (arrows h₁) (StableReal.atlas h₂) h₂ (τ).symm 2
          (-cotangentForm (localized h₁ 1 ε))).val.val (i₂ l) y)
        (-(localized h₁ 2 δ).curvature.val (i₂ l) y) 2 2)) := by
  have he := (double_read h₀ L.N L.height L.bound
    (show (1 : Fin 2) ≠ 0 by decide) ε δ).2
  have ht : (τ).symm = swapFresh 2 := rfl
  rw [ht,map_neg]
  have hp : probe (WP.dimension 5 4) (grid (boundaryValue 5 2)) =
      ∑ l, ∫ x, bidegree h₀ L.N 1 0 ε δ l x := he.symm
  have hl := fifth_grid_limit
  rw [hp] at hl
  exact hl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
