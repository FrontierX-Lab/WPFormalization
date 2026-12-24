import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistRate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSpeedUnit

/-! Control the actual separation of the two marks by the physical length. -/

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

local notation "Dom" i:max => LocalChart.domain (FramedChart.coordinates (source hr i))
local notation "c₂" => ContinuousLinearEquiv.symm c₁

open _root_.CategoryTheory
local notation "Qd" => source hr

variable {i j : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}


open Physical.Weak.Annuli
local notation "ρ₀" => Collision.Weight.squared (W₀ t) (sectionAt hr t)



open WP.Geometry.Prestable Forget.Fibre
local notation "idx" => Projection.onIndex F₀ i
local notation "m₀" => Projection.onChart F₀ i
local notation "B₀" => StableMarkedFamilyOver.family (Pieces.family (domains hr) idx)
local notation "T" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable B₀)
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (domains hr idx)) y
local notation "mk₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable B₀)
local notation "H₀" => System.FamilyGerm (P := domains hr) (j := idx)

set_option maxHeartbeats 1100000 in
-- Pass the marking coordinate unit through the real model of the physical chart.
theorem waist_gap_rate (hx : x ∈ (Y₀).chart i)
    (hz : (sectionAt hr t).coord i x = 0)
    {H : Model (WP.dimension g n) × ℂ → Point T}
    {c : Point T → Model (WP.dimension g n) × ℂ}
    (hc : H₀ H c (m₀ (c₁ x), 0))
    (ht : H (m₀ (c₁ x), 0) = o₀(m₀ (c₁ x)) ≫ mk₀ t)
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ y in 𝓝 x, y ∈ interior hr i → ∀ L : ℝ, 0 < L → K.moment i y = L ^ 2 / 2 →
      L * Real.log (4 * R / ‖Genus.spinGap hr i t c (c₁ y)‖) ≤ 8 * Real.pi ^ 2 := by
  have hz' : (sectionAt hr t).coord i ((c₂) (c₁ x)) = 0 := by simpa using hz
  obtain ⟨u,ha,hu,he⟩ := Genus.spin_gap_unit hr i (x := c₁ x) hx t hz' hc ht
  exact K.marking_rate hx hz hR (D := fun y => Genus.spinGap hr i t c (c₁ y))
    (u := fun y => u (c₁ y)) (ha.continuousAt.comp (c₁).continuous.continuousAt) hu
    ((c₁).continuous.continuousAt.eventually he)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
