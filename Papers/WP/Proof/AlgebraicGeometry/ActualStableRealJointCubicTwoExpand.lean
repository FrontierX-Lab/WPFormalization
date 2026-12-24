import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityFluxFifth

/-! Expand the transverse derivative of the actual second-pair weight. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

open Collision (stable_succ)
open Surface Forget.Fibre Forget.Fibre.System Relative

namespace Drop.MeasuredCut

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁
local notation "c₁" => complexify d₁
local notation "I₁" => Index (families hr₁)

local notation "P₁" => actualWPPeripheral g (n + 1) hr₁
local notation "D₁" => actualWPPants g (n + 1) hr₁
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₁" i:max z:max => Pieces.curve (domains hr₁) i (c₁ z)
attribute [local instance] finiteType
open Sparse
local notation "Y₀" => realDiagram (arrows hr)
local notation "J₀" => SmoothCurves.rotation d₁

open Physical.Weak Forget.Descent WP.External.TopPairing
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y

variable {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (τ : Equiv.Perm (Fin (n + 1)))

theorem transverse_linear {d : ℕ} (Q T : Alt d 2) (β : Alt d 1) (ξ : RealModel d →L[ℝ] ℝ)
    (r : ℝ) (j : ℕ) :
    bendCoeff Q T β (r • ξ) j = r * bendCoeff Q T β ξ j := by
  simp only [bendCoeff_stationary,Finset.mul_sum,flux_smul]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem transverse_expand (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (ε : ℝ) {s : ℝ} (hs : 0 < s) (hv : 3 * s ^ 2 ≤ b / 4)
    (l : b₀) {y : V} (hy : y ∈ interior hr (i₀ l)) :
    let G := K.secondRise L hK hL τ (pow_pos hs 2) hv
    K.jointBend G ε s l y =
      ∑ j : Fin (1 + 1), orderWeight j.val *
        (iteratedDeriv (1 - j.val) (rise s) (K.moment (i₀ l) y) *
          (iteratedDeriv 3 (rise (s ^ 2)) (K.otherMoment τ u (i₀ l) y) *
            K.pairBend τ u ε j.val l y)) := by
  intro G
  rw [jointBend,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [G, pairBend]
  rw [K.second_rise_deriv L hK hL τ _ hv _ hy,transverse_linear]
  ring

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
