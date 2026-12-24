import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyExchangeSample
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoMove

/-! Moving an arbitrary closed background through a relabelling preserves the weighted mass. -/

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

open Sparse.Cubic.JointCap

theorem many_sample_exchange (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ActualReflection hr₁ L.J) (hM : GoodPotential hr₁ L.N)
    (E : (Y₀).closedForms 2) (G W : CrossWeight hr)
    (hGW : ∀ {i j : I₁} {φ : V → V} {x : V}, PairPath (hr := hr) τ i j φ x →
      x ∈ interior hr i → G.value i x = W.value j (φ x)) :
    K.manySample (movedClosed (arrows hr) (StableReal.atlas hr₁) hr₁ τ.symm 2 E) G =
      L.manySample E W := by
  let T := movedClosed (arrows hr) (StableReal.atlas hr₁) hr₁ τ.symm 2 E
  refine density_exchange hr τ (K.many_sample_continuous T G)
    (L.many_sample_continuous E W) (K.many_sample_integrable T G)
    (L.many_sample_integrable E W) (K.many_sample_compatible T G)
    (L.many_sample_compatible E W) ?_
  intro i j φ x hx hp
  have hq := K.pair_form L hK hN hL hM hp hx
  have he : T.val.val i x = (E.val.val j (φ x)).compContinuousLinearMap (fderiv ℝ φ x) :=
    moved_read (arrows hr) (StableReal.atlas hr₁) hr₁ τ.symm E.val hx.1 (pair_across hp)
  rw [manySampleDensity,manySampleDensity,hGW hp hx,hq,he,many_liouville_pull,mul_left_comm]

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
