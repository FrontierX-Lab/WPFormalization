import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeShiftDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePatchSum

/-! The weighted real phase has a smooth numerator and a common directional derivative. -/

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

variable {i : Index (families (stable_succ hr))} {x τ : RealModel (WP.dimension g (n + 1))}

def shiftMass (p : K.PhasePatch i) (y : V) := p.weight y * p.shift y

theorem shift_smooth (p : K.PhasePatch i) (hx : x ∈ interior hr i) (hy : x ∈ p.domain) :
    ContDiffAt ℝ 1 p.shift x := by
  refine K.phase_correction (v := p.weight) (w := p.unit)
    (b := p.orbit) (U := p.outer) i hx ?_
  filter_upwards [p.isOpen.eventually_mem hy,(interior_open hr i).eventually_mem hx]
    with y hy' hx' using p.phase y hy' hx'

theorem shiftMass_vanish (p : K.PhasePatch i) (hy : x ∉ p.domain) :
    K.shiftMass p =ᶠ[𝓝 x] 0 := by
  have hz : p.weight =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (mt (@p.covered x) hy)
  filter_upwards [hz] with y he
  rw [shiftMass,he,Pi.zero_apply,zero_mul]

theorem shiftMass_smooth (p : K.PhasePatch i) (hx : x ∈ interior hr i) :
    ContDiffAt ℝ 1 (K.shiftMass p) x := by
  by_cases hy : x ∈ p.domain
  · exact (K.patch_smooth p hx).mul (K.shift_smooth p hx hy)
  exact contDiffAt_const.congr_of_eventuallyEq (K.shiftMass_vanish p hy)

theorem shiftMean_smooth (S : Finset (K.PhasePatch i)) (hx : x ∈ interior hr i)
    (hp : 0 < K.patchSum S x) : ContDiffAt ℝ 1 (K.shiftMean S) x := by
  have h : ContDiffAt ℝ 1 (fun y => ∑ p ∈ S, K.shiftMass p y) x :=
    ContDiffAt.sum fun p _ => K.shiftMass_smooth p hx
  exact h.div (K.sum_smooth S hx) hp.ne'

theorem shiftMass_speed (p : K.PhasePatch i) (hx : x ∈ interior hr i)
    (hn : liouville (Ω₁ i x) ≠ 0)
    (ht : ∀ z, (Ω₁ i x) ![τ, z] = -fderiv ℝ (K.moment i) x z)
    (c : ℝ) (hc : x ∈ p.domain → fderiv ℝ p.shift x τ = c) :
    fderiv ℝ (K.shiftMass p) x τ = p.weight x * c := by
  by_cases hy : x ∈ p.domain
  · unfold shiftMass
    rw [fderiv_fun_mul ((K.patch_smooth p hx).differentiableAt one_ne_zero)
      ((K.shift_smooth p hx hy).differentiableAt one_ne_zero)]
    simp [hc hy,K.patch_speed p hx hn ht]
  have hz : p.weight x = 0 :=
    not_ne_iff.mp fun h => hy (p.covered (subset_closure h))
  rw [(K.shiftMass_vanish p hy).fderiv_eq,fderiv_zero,hz,zero_mul]
  rfl

end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
