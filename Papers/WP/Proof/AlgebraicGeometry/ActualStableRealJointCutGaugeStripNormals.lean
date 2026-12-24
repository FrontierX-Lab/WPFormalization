import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeShield
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStripRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutMixedDense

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

theorem strip_normals (hT : K.atlas.Transverse hr₁) (j : ℕ)
    {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 16) (i : J₀) {x : V} (hx : x ∈ K.strip i)
    (hn : liouville (Ω₁ i x) ≠ 0) :
    fderiv ℝ (K.shield s i) x ∈ Submodule.span ℝ
      (otherNormals (Ω₁ i x) (B₂ j i x) (K.bending i x) (K.connection i x)
        (fderiv ℝ (K.moment i) x)) := by
  obtain ⟨m,hm,he⟩ := chart_lift hr K.waist K.J K.O K.plots i x hx.1.2
  refine K.shield_span hs hu i hm he _ ?_
  intro w hw
  obtain ⟨τ,hτ,hν,hμ,ht,hw',hb⟩ := K.second_vector hT i hx.1.2 hm he hn
    (K.strip_active i hx) w hw
  refine ⟨τ,hτ,hν,hμ,ht,fun v hv => ⟨hw' v hv,?_,hb v⟩⟩
  rw [K.second_read j i x ht hb v (hw' v hv),(K.strip_slope j i hx).1,
    _root_.neg_apply,hμ,neg_zero,zero_mul]

theorem strip_frequent (hT : K.atlas.Transverse hr₁) (j : ℕ)
    {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 16) (i : J₀) {x : V} (hx : x ∈ K.strip i) :
    ∃ᶠ y in 𝓝 x, fderiv ℝ (K.shield s i) y ∈ Submodule.span ℝ
      (otherNormals (Ω₁ i y) (B₂ j i y) (K.bending i y) (K.connection i y)
        (fderiv ℝ (K.moment i) y)) := by
  have hn := dense_rank (sectionFN (F₁) K.waist) (C₁) K.J _ K.cuffs i x hx.1.2
  exact (hn.and_eventually ((K.strip_open i).eventually_mem hx)).mono fun y h =>
    K.strip_normals hT j hs hu i h.2 h.1

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
