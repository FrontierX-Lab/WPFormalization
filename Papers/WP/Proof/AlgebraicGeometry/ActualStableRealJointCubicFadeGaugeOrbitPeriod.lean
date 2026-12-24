import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugeOrbitStep

/-! A full FN turn removes the phase and the constant part of the compact connection. -/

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

def orbitArea (p : K.PhasePatch i) (ε : ℝ) (x : V) (h s : ℝ) :=
  (K.orbitConnection ε i (p.orbit x s) - K.orbitConnection ε i x)
    (p.orbit x (s + h) - p.orbit x s)

theorem orbit_inside (p : K.PhasePatch i) (hx : x ∈ interior hr i)
    (hw : p.weight x ≠ 0) :
    Continuous (p.orbit x) ∧ ∀ s, p.orbit x s ∈ interior hr i ∧
      p.orbit x s ∈ p.domain ∧ ∀ u, p.orbit (p.orbit x s) u = p.orbit x (s + u) := by
  obtain ⟨_,_,_,_,_,_,_,hc,ha⟩ := p.phase x (p.covered (subset_closure hw)) hx
  refine ⟨hc,fun s => ?_⟩
  obtain ⟨_,_,hs,_,hg,_,he⟩ := ha s
  exact ⟨hs,p.covered (subset_closure (he.trans_ne hw)),fun u =>
    (hg u).trans (congrArg (p.orbit x) (add_comm u s))⟩

theorem orbit_area_continuous (p : K.PhasePatch i) (hx : x ∈ interior hr i)
    (hw : p.weight x ≠ 0) (ε h : ℝ) :
    Continuous (K.orbitArea p ε x h) := by
  obtain ⟨hc,ha⟩ := K.orbit_inside p hx hw
  have hc' : Continuous (K.orbitConnection ε i ∘ p.orbit x) :=
    ((K.orbitConnection_smooth ε i).continuousOn).comp_continuous hc fun s => (ha s).1.1
  exact (hc'.sub continuous_const).clm_apply
    ((hc.comp (continuous_id.add continuous_const)).sub hc)

theorem orbit_step_shift (p : K.PhasePatch i) (hx : x ∈ interior hr i)
    (hw : p.weight x ≠ 0) {k : ℝ} (hk : Periodic (p.orbit x) k) (ε h : ℝ) :
    (∫ s in (0 : ℝ)..k, K.orbitStep p ε (p.orbit x s) h) =
      -(∫ s in (0 : ℝ)..k, K.orbitArea p ε x h s) := by
  obtain ⟨hc,ha⟩ := K.orbit_inside p hx hw
  let f := fun s => p.shift (p.orbit x s) + K.orbitConnection ε i x (p.orbit x s)
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    exact (((K.shift_smooth p (ha s).1 (ha s).2.1).continuousAt.comp hc.continuousAt).add
      ((K.orbitConnection ε i x).continuous.continuousAt.comp hc.continuousAt))
  have hp : Periodic f k := by intro s; simp only [f,hk s]
  have hg : Continuous (fun s => f (s+h)) := hf.comp (continuous_id.add (continuous_const (y := h)))
  have he : (fun s => K.orbitStep p ε (p.orbit x s) h) =
      fun s => (f s - f (s+h)) - K.orbitArea p ε x h s := by
    funext s
    simp only [orbitStep, orbitArea, (ha s).2.2 h, f, _root_.sub_apply, map_sub]
    ring
  rw [he, intervalIntegral.integral_sub
      ((hf.intervalIntegrable _ _).sub (hg.intervalIntegrable _ _))
      ((K.orbit_area_continuous p hx hw ε h).intervalIntegrable _ _),
    intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    integral_shift hp h,sub_self,zero_sub]

theorem orbit_step_period (p : K.PhasePatch i) (hp : p.CenteredPatch)
    (hx : x ∈ interior hr i) (hw : p.weight x ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ Periodic (p.orbit x) k ∧ ∀ ε h,
      (∫ s in (0 : ℝ)..k, K.orbitStep p ε (p.orbit x s) h) =
        -(∫ s in (0 : ℝ)..k, K.orbitArea p ε x h s) := by
  obtain ⟨_,⟨_,k,_,_,hk,hb,_⟩,_⟩ := hp x (p.covered (subset_closure hw)) hx
  exact ⟨k,hk,hb,K.orbit_step_shift p hx hw hb⟩

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
