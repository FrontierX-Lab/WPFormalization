import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoDensity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoFirst

/-! Fix the sign of the curvature coefficient in the first annular limit. -/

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

variable (hr) in
def coveredMass (F : I₁ → V → ℝ) :=
  ∑ l : b₀, ∫ y, ((V₀).normalized S₀ l).realWeight y * F (i₀ l) y

theorem pair_square_mass (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (hd : 1 < d₁) (ε : ℝ) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) (hv : 3 * s ^ 2 ≤ b / 4) :
    K.pairSquare τ u ε s = 2 * coveredMass hr
      (K.pencilDensity (fixedCollision hr t ε)
        (K.secondRise L hK hL τ (pow_pos hs 2) hv) (K.crossRise hs hu 0) 2) := by
  rw [pairSquare,coveredMass,neg_mul,← mul_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h₀ : (K.crossRise hs hu 0).value (i₀ l) y = rise s (K.moment (i₀ l) y) := by
    change iteratedDeriv 0 (rise s) _ = _
    rw [iteratedDeriv_zero]
  have h₂ : (K.secondRise L hK hL τ (pow_pos hs 2) hv).value (i₀ l) y =
      iteratedDeriv 2 (rise (s ^ 2)) (K.otherMoment τ u (i₀ l) y) := rfl
  simp only [pencilDensity,h₀,h₂,← K.height_cap_coeff_one,K.height_cap_order hd]
  have he : (fixedCollision hr t ε).form (i₀ l) y =
      -(localized hr t ε).curvature.val (i₀ l) y := rfl
  rw [he]
  ring

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
