import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugePowerProduct
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugePowerStokes

/-! The sum of exact power corrections has zero annular mass. -/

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

open Physical.Weak.RingFlux

def powerCoeff (k h j : ℕ) (δ : ℝ) (l : C) (y : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y *
    bendCoeff (K.N.metrics.curvature 0 i y) (K.innerBend S k i y)
      (Weak.df (K.powerShift S k h i) y) (fderiv ℝ (K.radialCut δ i) y) j

theorem power_coeff_masked (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (hS : K.FullBand S) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k h j : ℕ, K.masked (K.powerCoeff S k h j δ) 0 := by
  filter_upwards [K.power_stationary_masked S hK hT hS] with δ hd k h j
  have he (l : C) (y : V) : K.powerCoeff S k h j δ l y =
      ∑ i : Fin (d₀ + 1), stationaryWeight j i * K.powerStationary S k h δ (node i) l y := by
    unfold powerCoeff powerStationary
    dsimp only
    rw [bendCoeff_stationary, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  simpa only [mul_zero, Finset.sum_const_zero] using K.masked_sum
    (stationaryWeight (d := d₀) j) (fun i => K.powerStationary S k h δ (node i))
    (fun _ => 0) (fun i => hd k h (node i)) he

def powerExact (k : ℕ) (δ : ℝ) (l : C) (y : V) :=
  ∑ j ∈ Finset.range d₀, shiftFactor j * K.powerCoeff S k (j - 1) j δ l y

theorem power_exact_masked (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (hS : K.FullBand S) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, K.masked (K.powerExact S k δ) 0 := by
  filter_upwards [K.power_coeff_masked S hK hT hS] with δ hd k
  have he (l : C) (y : V) : K.powerExact S k δ l y =
      ∑ i : Fin d₀, shiftFactor i.val * K.powerCoeff S k (i.val - 1) i.val δ l y :=
    (Fin.sum_univ_eq_sum_range
      (fun j => shiftFactor j * K.powerCoeff S k (j - 1) j δ l y) d₀).symm
  simpa only [mul_zero, Finset.sum_const_zero] using K.masked_sum
    (fun i : Fin d₀ => shiftFactor i.val)
    (fun i => K.powerCoeff S k (i.val - 1) i.val δ)
    (fun _ => 0) (fun i => hd k (i.val - 1) i.val) he

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
