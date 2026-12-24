import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHorizontalNormal

/-! Independent interpolation of both endpoints does not create flux through the side barrier. -/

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

namespace Cycles.HorizontalPatch

variable {hr} {t : Fin n} {a : ℝ} {K : MeasuredCut hr t a} {δ : ℝ}

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x


variable (S : Family K δ)
variable {i : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}


variable (ρ σ ψ : ℝ → ℝ)

theorem radial_no_flux_regular (hρ : ContDiff ℝ 1 ρ) (hσ : ContDiff ℝ 1 σ)
    (hT : K.atlas.Transverse hr₁) {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 16)
    (hδ : 2 * s ≤ δ) (c d : ℝ) (hx : x ∈ collar S i) (hn : liouville (Ω₁ i x) ≠ 0) :
    boundaryFlux (radialLevel S ρ c i x) (radialLevel S σ d i x)
      (radial S ψ i x) (fderiv ℝ (K.shield s i) x) = 0 := by
  refine flux_span _ _ _ _ ?_ (shield_span S hT hs hu hδ hx hn)
  intro ν hν
  obtain ⟨τ, hτ, h₀, _, ht, hv⟩ := radial_normal S hx hν
  refine flux_cancel _ _ _ _ τ hτ h₀ (ht ψ) (hv ρ hρ c) ?_
  rw [add_sub_cancel]
  exact hv σ hσ d

theorem radial_no_flux (hρ : ContDiff ℝ 1 ρ) (hσ : ContDiff ℝ 1 σ)
    (hψ : ContDiff ℝ 1 ψ) (hT : K.atlas.Transverse hr₁)
    {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 16) (hδ : 2 * s ≤ δ)
    (c d : ℝ) (hx : x ∈ collar S i) :
    boundaryFlux (radialLevel S ρ c i x) (radialLevel S σ d i x)
      (radial S ψ i x) (fderiv ℝ (K.shield s i) x) = 0 := by
  have hc := boundary_continuous (radial_level_closed S ρ hρ c hx)
    (radial_level_closed S σ hσ d hx) (radial_pair S ψ hψ hx)
    ((K.shield_regular hs (by linarith) i hx.1.1).1.continuousAt_fderiv one_ne_zero)
  have hn := dense_rank (sectionFN (F₁) K.waist) (C₁) K.J _ K.cuffs i x hx.1.1.2
  refine frequent_eq hc continuousAt_const ?_
  exact (hn.and_eventually ((collar_open S i).eventually_mem hx)).mono fun y h =>
    radial_no_flux_regular S ρ σ ψ hρ hσ hT hs hu hδ c d h.2 h.1

end Cycles.HorizontalPatch

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
