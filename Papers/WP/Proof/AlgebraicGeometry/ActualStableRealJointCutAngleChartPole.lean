import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCoreMajorant

/-! Compare the angular term of the level integral on the whole physical annulus. -/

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


def chartPole (_K : MeasuredCut hr t a) (i : J₀) (y : V) : Alt d₀ 1 :=
  a • realChernCoefficient.compContinuousAlternatingMap
    (complexLineGaugeForm (fun z => ((sectionAt hr t).coord i z)⁻¹) y)

def chartCorrection (_K : MeasuredCut hr t a) (ε : ℝ) (i : J₀) (y : V) : Alt d₀ 1 :=
  a • realChernCoefficient.compContinuousAlternatingMap ((localized hr t ε).localForm i y)

theorem pole_decomposition (ε : ℝ) (i : J₀) (y : V) :
    K.outerAngle ε i y = K.chartPole i y - K.chartCorrection ε i y := by
  let P := ContinuousLinearMap.compContinuousAlternatingMapCLM
    ℝ V ℂ ℝ (Fin 1) realChernCoefficient
  change a • P (_ - _) = _
  rw [map_sub,smul_sub]
  rfl

theorem chart_bounds (ε : ℝ) (l : b₀) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ ((V₀).piece l).realSupport,
      ‖K.capCurv ε (i₀ l) y‖ ≤ R ∧ ‖K.chartCorrection ε (i₀ l) y‖ ≤ R := by
  let P := ContinuousLinearMap.compContinuousAlternatingMapCLM
    ℝ V ℂ ℝ (Fin 1) realChernCoefficient
  have hi : ((V₀).piece l).realSupport ⊆ (Y₀).chart (i₀ l) :=
    fun _ hy => ((V₀).piece l).inside hy
  have hA : ContinuousOn (K.capCurv ε (i₀ l)) ((V₀).piece l).realSupport :=
    ((((localized hr t ε).curvature.property.1 (i₀ l)).continuousOn.const_smul a).neg).mono hi
  have hB : ContinuousOn (K.chartCorrection ε (i₀ l)) ((V₀).piece l).realSupport :=
    ((P.continuous.comp_continuousOn
      ((localized hr t ε).smooth (i₀ l)).continuousOn).const_smul a).mono hi
  obtain ⟨B,hb⟩ := ((V₀).piece l).compactReal.exists_bound_of_continuousOn hA
  obtain ⟨C,hc⟩ := ((V₀).piece l).compactReal.exists_bound_of_continuousOn hB
  exact ⟨max 0 (max B C),le_max_left _ _,fun y hy =>
    ⟨(hb y hy).trans (le_max_of_le_right (le_max_left _ _)),
      (hc y hy).trans (le_max_of_le_right (le_max_right _ _))⟩⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
