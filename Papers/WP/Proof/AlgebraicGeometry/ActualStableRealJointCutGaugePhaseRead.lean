import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeShieldSupport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleRegularUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleRealLift

/-! Pull regular readings back to the real coordinates of the measured cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x


open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))

local notation "Vd" => Model d₀
local notation "N₁" => BorderedWP.Moduli (P₁) 0
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₂" i:max y:max => Pieces.curve (domains hr₁) i y
local notation "T₁" t:max => pairTurn hr₁ 0 (Fin.succ t)
open Cycles Function

theorem read_measured (i : J₀) {y : V} (hy : y ∈ interior hr i)
    {p : Vd → N₁} (hp : ∀ x ∈ interior hr i, p (c₁ x) = K.projection i x)
    {w : Vd → ℂ} (hw : RegularRead hr p w (c₁ y)) :
    RegularRead hr (K.projection i) (w ∘ (c₁)) y := by
  intro E _ _ _ x u hu hc m hm he
  refine hw ((c₁) ∘ u) (congrArg (c₁) hu) ((c₁).continuous.continuousAt.comp hc) m hm ?_
  have ha : u x ∈ interior hr i := hu.symm ▸ hy
  filter_upwards [he,hc.eventually ((interior_open hr i).eventually_mem ha)] with z hz hz'
  exact hz.trans (hp (u z) hz').symm

theorem read_through (i : J₀) (τ : Raw → Raw)
    (hj : ∀ (Y : Physical.Object g (n + 1)) (hy : Smooth Y.prestable.projection)
      (u : Raw), (Surface.orbitIdentification hr₁ (Surface.uniformizes hr₁)
        (Surface.algebraizes hr₁) (Surface.Comparison.algebraic_maps hr₁)).proj Y hy = toModuli u →
        K.J.proj Y hy = toModuli (τ u))
    {p : Vd → N₁} (hp : ∀ y ∈ (source hr i).coordinates.domain,
      ∀ (_ : Smooth (Y₂ i y).prestable.projection) (r : Raw),
        Surface.UniformizedBy hr₁ (Y₂ i y) r → p y = toModuli (τ r))
    (x : V) (hx : x ∈ interior hr i) : p (c₁ x) = K.projection i x := by
  let Y := (A₀).curve i (c₁ x)
  let _ : Smooth Y.prestable.projection := hx.2.2
  obtain ⟨r,hr'⟩ := Surface.uniformizes hr₁ Y
  unfold projection
  rw [hp _ hx.1 hx.2.2 r hr',K.J.point_eq hr₁ _ _ hx.2]
  exact (hj Y hx.2.2 r
    (Surface.UniformizedBy.unique hr₁ _ r (Surface.uniformizes hr₁ Y).choose_spec hr')).symm


end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
