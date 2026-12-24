import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapClosed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedSide
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoSpin

/-! A compact closed representative gives a bounded Stokes background on the interior. -/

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

open Sparse.Cubic.JointCap

variable (hr) in
def onInterior (w : (Y₀).closedForms 2) : FixedClosed hr where
  form := w.val.val
  closed i x hx := by
    have ho := ((Y₀).chartOpen i).eventually_mem hx.1
    have ht := Differentials.smoothAt
      (ho.mono fun _ hy => (Y₀).smoothAt w.val i hy)
    refine ht.congr .rfl ?_
    filter_upwards [ho] with y hy
    have h : (Y₀).differential 2 w.val = 0 := w.property
    have hw := congrArg (fun f : (Y₀).forms 3 => f.val i y) h
    change ((Y₀).chart i).indicator (extDeriv (w.val.val i)) y = 0 at hw
    rw [Set.indicator_of_mem hy] at hw
    exact hw.symm
  invariant e y hy _ := w.val.property.2.2 e y hy

theorem interior_bounded (w : (Y₀).closedForms 2) :
    (onInterior hr w).ChartBounded :=
  FixedClosed.chartBounded_of_continuous _ fun i => (w.val.property.1 i).continuousOn

variable (hr) in
def movedCap (τ : Equiv.Perm (Fin (n + 1))) (t : Fin n) (ε : ℝ) : (Y₀).closedForms 2 :=
  movedClosed (arrows hr) (StableReal.atlas hr₁) hr₁ τ 2
    (-cotangentForm (localized hr t ε))

theorem moved_cap_bounded (τ : Equiv.Perm (Fin (n + 1))) (t : Fin n) (ε : ℝ) :
    (onInterior hr (movedCap hr τ t ε)).ChartBounded :=
  interior_bounded _

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
