import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadePoleMask
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugePowerTrace

/-! Discard the smooth angular term and the exact phase differential on the same annulus. -/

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

local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "Q₁" => K.N.metrics.curvature 0

local notation "C" => Fin (Exists.choose (finite hr))

local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)


variable (S : K.PatchList)

def powerRemainder (k : ℕ) (ε δ : ℝ) (l : C) (y : V) :=
  K.powerPhysical S k δ l y - K.barePole ε δ l y

theorem power_split_regular (k : ℕ) (ε δ : ℝ) (l : C) (y : V) :
    K.powerRemainder S k ε δ l y =
      K.powerDifference S k ε δ l y - K.fadeCap ε δ l y := by
  rw [powerRemainder,powerDifference,K.bare_pole_sub]
  ring

theorem power_mask (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (hS : K.FullBand S) (hs : K.sharedRead S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, K.masked (K.powerRemainder S k ε δ)
      (volumeCoeff hr t a 1 - K.capSquareRingIntegral ε δ - K.regularSum ε δ) := by
  filter_upwards [K.power_difference_masked S hK hT hS hs he] with δ hd k
  rw [show K.powerRemainder S k ε δ = _ from funext fun l =>
    funext (K.power_split_regular S k ε δ l)]
  exact K.masked_sub (hd k) (K.regular_masked ε δ)

def powerReading (k : ℕ) (ε δ : ℝ) :=
  limUnder atTop (fun j => ∑ l, ∫ y,
    K.barrier j (i₀ l) y * K.powerRemainder S k ε δ l y)

theorem power_reading (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (hS : K.FullBand S) (hs : K.sharedRead S) {ε : ℝ} (he : 0 < ε) (k : ℝ → ℕ) :
    Tendsto (fun δ => K.powerReading S (k δ) ε δ) (𝓝[>] 0)
      (𝓝 (volumeCoeff hr t a 1 - K.capSquareIntegral ε)) := by
  refine (K.pole_limit he).congr' ?_
  filter_upwards [K.power_mask S hK hT hS hs he] with δ hδ
  exact (hδ (k δ)).2.limUnder_eq.symm

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
