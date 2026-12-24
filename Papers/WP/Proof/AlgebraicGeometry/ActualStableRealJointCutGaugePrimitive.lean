import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeShieldFlux
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeVolume

/-! Identify the cusp curvature and primitive exactly on the smaller presentation. -/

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

theorem primitive_pair (j : ℕ) : WeakPair hr (K.primitive j) (K.correctionForm j) := by
  have h := cut_overlap hr K.waist K.J K.O K.plots K.stable
    (Fin.succ_ne_zero t).symm K.small K.atlas K.widths j
  exact ⟨small_compatible hr (fun e _ hx hs => (h e hx hs).1),
    small_compatible hr (fun e _ hx hs => (h e hx hs).2),
    fun i x hx => chart_cut_weak hr K.waist K.J K.O K.plots K.stable
      (Fin.succ_ne_zero t).symm K.small K.atlas K.widths j i x hx.2⟩

theorem uncut_eq : regularPart hr K.N t 0 1 = K.N.metrics.curvature 0 := by
  funext i x
  simp [regularPart]

theorem uncut_mass : finiteDensity hr (K.N.metrics.curvature 0) ∧
    totalDensity hr (K.N.metrics.curvature 0) = capVolume hr t 0 0 := by
  rw [← K.uncut_eq]
  exact ⟨regularPart_integrable hr K.N K.height K.bound t 0 1,
    regularPart_mass hr K.N K.height K.bound t 0 1⟩

theorem strip_direction (j : ℕ) (i : J₀) {x : V} (hx : x ∈ K.strip i) :
    ∃ᶠ y in 𝓝 x, Direction (Ω₁ i y) (B₂ j i y) (K.bending i y)
      (K.connection i y) (K.primitive j i y) (fderiv ℝ (K.moment i) y)
      (a - K.moment i y) := by
  have hn := dense_rank (sectionFN (F₁) K.waist) (C₁) K.J _ K.cuffs i x hx.1.2
  refine (hn.and_eventually ((K.strip_open i).eventually_mem hx)).mono ?_
  rintro y ⟨hy,h⟩
  obtain ⟨τ,ht,hb,hw⟩ := K.regular_turn i h.1.2 hy (h.2.trans (half_lt_self K.positive))
  obtain ⟨hB,he⟩ := K.strip_read j i h ht hb hw
  exact ⟨τ,ht,he,hw,hB,hb⟩

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
