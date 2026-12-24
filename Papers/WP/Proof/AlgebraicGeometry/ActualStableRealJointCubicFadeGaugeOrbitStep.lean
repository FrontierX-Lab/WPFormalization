import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleTraceEstimate

/-! The physical angular defect is the derivative of an actual orbit increment. -/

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


open Cycles Function

variable {i : Index (families (stable_succ hr))}
  {x τ : RealModel (WP.dimension g (n + 1))}

def orbitConnection (_K : MeasuredCut hr t a) (ε : ℝ) (i : J₀) (x : V) : V →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
    (0 : Fin 1)).symm
      (realChernCoefficient.compContinuousAlternatingMap ((localized hr t ε).localForm i x))

theorem orbitConnection_apply (ε : ℝ) (i : J₀) (x v : V) :
    K.orbitConnection ε i x v =
      realChernCoefficient ((localized hr t ε).localForm i x ![v]) := by
  let P := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)
  exact congrArg (fun m => m ![v]) (P.apply_symm_apply
    (realChernCoefficient.compContinuousAlternatingMap ((localized hr t ε).localForm i x)))

theorem orbitConnection_smooth (ε : ℝ) (i : J₀) :
    ContDiffOn ℝ ∞ (K.orbitConnection ε i) ((Y₀).chart i) := by
  let P := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)
  let A := ContinuousLinearMap.compContinuousAlternatingMapCLM
    ℝ V ℂ ℝ (Fin 1) realChernCoefficient
  exact P.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (A.contDiff.comp_contDiffOn ((localized hr t ε).smooth i))

def orbitStep (p : K.PhasePatch i) (ε : ℝ) (y : V) (h : ℝ) :=
  p.shift y - p.shift (p.orbit y h) - K.orbitConnection ε i y (p.orbit y h - y)

theorem orbit_step_deriv (p : K.PhasePatch i) (ε : ℝ) (hx : x ∈ interior hr i)
    (hy : x ∈ p.domain) (hn : liouville (Ω₁ i x) ≠ 0)
    (ht : ∀ z, (Ω₁ i x) ![τ, z] = -fderiv ℝ (K.moment i) x z) :
    HasDerivAt (K.orbitStep p ε x) (collisionAngular hr t ε i x ![τ] - 1) 0 := by
  have hp := p.phase x hy hx
  have hd := K.phase_deriv i hx hn ht hp
  have hz : p.orbit x 0 = x := hp.2.2.2.2.2.2.1
  have hs := K.shift_smooth p hx hy
  have hs' : HasFDerivAt p.shift (fderiv ℝ p.shift x) (p.orbit x 0) := by
    rw [hz]
    exact (hs.differentiableAt one_ne_zero).hasFDerivAt
  have hu := K.patch_unit p hx hy hn ht
  rw [liftedAngle_eq hr t i p.shift ε hx hs τ] at hu
  have he : collisionAngular hr t ε i x ![τ] - 1 =
      -fderiv ℝ p.shift x τ - K.orbitConnection ε i x τ := by
    rw [K.orbitConnection_apply]
    linarith
  rw [he]
  exact ((hs'.comp_hasDerivAt 0 hd).const_sub (p.shift x)).sub
    ((K.orbitConnection ε i x).hasFDerivAt.comp_hasDerivAt 0 (hd.sub_const x))

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
