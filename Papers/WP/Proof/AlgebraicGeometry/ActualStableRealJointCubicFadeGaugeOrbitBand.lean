import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugeOrbitPeriod
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentContraction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeBand

/-! Read the zeroth cap density and the signed band directly on the physical orbit. -/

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

theorem orbit_initial (p : K.PhasePatch i) (hx : x ∈ interior hr i)
    (hy : x ∈ p.domain) (hn : liouville (Ω₁ i x) ≠ 0) (hm : K.moment i x < a) :
    ∀ z, (Ω₁ i x) ![deriv (p.orbit x) 0, z] = -fderiv ℝ (K.moment i) x z := by
  obtain ⟨τ,_,_,ht⟩ := K.regular_turn i hx.2 hn hm
  rw [(K.phase_deriv i hx hn ht (p.phase x hy hx)).deriv]
  exact ht

theorem orbit_cap_zero (ε : ℝ) (u : ℝ → ℝ) (l : C) (y : V) (p : K.PhasePatch (i₀ l))
    (hx : y ∈ interior hr (i₀ l)) (hy : y ∈ p.domain)
    (hn : liouville (K.N.metrics.curvature 0 (i₀ l) y) ≠ 0) (hm : K.moment (i₀ l) y < a) :
    K.heightCapFlux 0 ε u l y - K.baseDensity (deriv u) l y =
      deriv (K.orbitStep p ε y) 0 * K.baseDensity (deriv u) l y := by
  have ht := K.orbit_initial p hx hy hn hm
  rw [(K.orbit_step_deriv p ε hx hy hn ht).deriv]
  let i := i₀ l
  let Q := K.N.metrics.curvature 0 i y
  let E := -(localized hr t ε).curvature.val i y
  let β := collisionAngular hr t ε i y
  let m := K.moment i y
  let w := ((V₀).normalized S₀ l).realWeight y
  change w * (deriv u m * bendCoeff Q E β (fderiv ℝ (K.moment i) y) 0) -
    deriv u m * (w * liouville Q) =
      (β ![deriv (p.orbit y) 0] - 1) * (deriv u m * (w * liouville Q))
  rw [bendCoeff_zero,cap_stationary Q β _ _ ht]
  ring

theorem orbit_band_defect (ε s : ℝ) (l : C) (y : V) (p : K.PhasePatch (i₀ l))
    (hx : y ∈ interior hr (i₀ l)) (hy : y ∈ p.domain)
    (hn : liouville (K.N.metrics.curvature 0 (i₀ l) y) ≠ 0) (hm : K.moment (i₀ l) y < a) :
    let i := i₀ l
    let Q := K.N.metrics.curvature 0 i y
    let E := -(localized hr t ε).curvature.val i y
    let β := collisionAngular hr t ε i y
    let m := K.moment i y
    let u := rise s
    K.bandDefect ε s l y =
    ((V₀).normalized S₀ l).realWeight y * (deriv (K.orbitStep p ε y) 0 *
      (deriv (deriv u) m * liouville Q -
        deriv u m * deriv (fun z : ℝ => liouville (Q + z • E)) 0) -
      deriv u m * flux Q 0 β (capSlot E (deriv (p.orbit y) 0))) := by
  intro i Q E β m u
  have ht := K.orbit_initial p hx hy hn hm
  rw [(K.orbit_step_deriv p ε hx hy hn ht).deriv,bandDefect,
    sub_eq_neg_add (K.heightCapFlux 0 ε (deriv (rise s)) l y)]
  exact K.height_cap_error ε u l y _ ht

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
