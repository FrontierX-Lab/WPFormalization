import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyWeightDeriv
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSegmentLinear

/-! Finite expansion of the transverse flux against a product of measured weights. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary
open WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Surface Forget.Fibre Forget.Fibre.System Relative
attribute [local instance] finiteType
open Sparse

namespace Drop.MeasuredCut

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "I₁" => Index (families hr₁)
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁

variable {ι : Type*} [Fintype ι] (u : ι → Fin n) (L : ∀ j, MeasuredCut hr (u j) a)
    (τ : ι → Equiv.Perm (Fin (n + 1)))
    (hK : ActualReflection (stable_succ hr) K.J)
    (hL : ∀ j, ActualReflection (stable_succ hr) (L j).J)
    (k : ι → ℕ) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4)

private def bendCovector {d : ℕ} (Q T : Alt d 2) (θ : Alt d 1) (r : ℕ) :
    (RealModel d →L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun ξ := bendCoeff Q T θ ξ r
  map_add' ξ ζ := by
    simp only [bendCoeff_stationary, flux_covector_add, mul_add, Finset.sum_add_distrib]
  map_smul' c ξ := transverse_linear Q T θ ξ c r

theorem many_bend [DecidableEq ι] (i : I₁) {y : V} (hy : y ∈ interior hr i)
    (Q T : Alt d₁ 2) (θ : Alt d₁ 1) (r : ℕ) :
    bendCoeff Q T θ (fderiv ℝ ((K.manyWeight u L τ hK hL k hs hu).value i) y) r =
      ∑ j, K.manyFactor u τ k s i y j *
        bendCoeff Q T θ (fderiv ℝ (K.otherMoment (τ j) (u j) i) y) r := by
  rw [K.many_deriv u L τ hK hL k hs hu i hy]
  change bendCovector Q T θ r _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => (bendCovector Q T θ r).map_smul _ _

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
