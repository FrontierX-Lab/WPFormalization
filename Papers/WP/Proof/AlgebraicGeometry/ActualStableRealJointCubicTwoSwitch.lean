import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityFluxFifth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoDensity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointExchangePath
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointFixedWeightActual

/-! Match the two cutoff factors, the fixed square and the Jacobian on the paired atlas. -/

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

theorem square_relabel (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ActualReflection hr₁ L.J) (hM : GoodPotential hr₁ L.N)
    (ε : ℝ) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ b / 4) (hv : 3 * s ^ 2 ≤ a / 4) :
    DensityRelabel hr τ
      (K.pencilDensity (onInterior hr (movedCap hr τ.symm u ε))
        (K.crossRise (pow_pos hs 2) hv 2) (K.fixedOtherRise L hK hL τ hs hu) 2)
      (L.pencilDensity (fixedCollision hr u ε)
        (L.secondRise K hL hK τ.symm (pow_pos hs 2) hv) (L.crossRise hs hu 0) 2) := by
  intro i j φ x hx hp
  have hj := pair_interior hp hx
  have h₁ : K.otherMoment τ u i x = L.moment j (φ x) :=
    (K.pair_germ L hK hL hp hx).self_of_nhds
  have h₂ : L.otherMoment τ.symm t j (φ x) = K.moment i x := by
    have e := K.joint_moment_change hK L hL hx.2 hj.2 hp.2.2.2.2.self_of_nhds
      (τ.symm 0) (τ.symm t.succ)
    rw [τ.apply_symm_apply,τ.apply_symm_apply] at e
    exact e
  have h₃ : (L.crossRise hs hu 0).value j (φ x) = rise s (L.moment j (φ x)) := by
    change iteratedDeriv 0 (rise s) _ = _
    rw [iteratedDeriv_zero]
  have h₄ : (L.secondRise K hL hK τ.symm (pow_pos hs 2) hv).value j (φ x) =
      (K.crossRise (pow_pos hs 2) hv 2).value i x :=
    congrArg (iteratedDeriv 2 (rise (s ^ 2))) h₂
  rw [pencilDensity,pencilDensity,K.fixed_other_rise_value L hK hL τ hs hu,
    Function.comp_apply,h₁,h₃,h₄,K.pair_form L hK hN hL hM hp hx,
    moved_cap_read hp hx.1 u ε,volume_pullback]
  change _ = _ * (_ * (_ * orderVolume _ (-(localized hr u ε).curvature.val j (φ x)) 2))
  ring

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
