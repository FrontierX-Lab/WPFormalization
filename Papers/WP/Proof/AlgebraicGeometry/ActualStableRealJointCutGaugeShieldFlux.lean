import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStripNormals
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakProportional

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

theorem primitive_read (j : ℕ) (i : J₀) (x : V) :
    K.primitive j i x =
      correction a (K.δ i j x) (K.moment i x) • K.connection i x := rfl

theorem shield_flux (hT : K.atlas.Transverse hr₁) (j : ℕ)
    {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 16) (i : J₀) {x : V}
    (hx : x ∈ interior hr i) (hn : liouville (Ω₁ i x) ≠ 0) :
    flux (Ω₁ i x) (K.correctionForm j i x) (K.primitive j i x)
      (fderiv ℝ (K.shield s i) x) = 0 := by
  rcases le_or_gt a (K.moment i x) with ha|ha
  · rw [K.primitive_read,(correction_zero (K.widths.2.1 i x hx.2 j).1 ha).1,zero_smul]
    have h := flux_sub (Ω₁ i x) (K.correctionForm j i x) 0 0 (fderiv ℝ (K.shield s i) x) 1
    simpa only [smul_zero,sub_zero,one_mul,sub_self] using h
  have hA := ha.trans_le (K.small.trans (show (turnRadius / 2) ^ 2 / 2 ≤ turnRadius ^ 2 / 2 by
    nlinarith [turnRadius_pos]))
  obtain ⟨m,hm,he⟩ := chart_lift hr K.waist K.J K.O K.plots i x hx.2
  refine flux_span _ _ _ {ξ | flux (Ω₁ i x) (K.correctionForm j i x) (K.primitive j i x) ξ = 0}
    (fun _ h => h) (K.shield_span hs hu i hm he _ ?_)
  intro w hw
  obtain ⟨τ,hτ,hν,_,ht,hw',hb⟩ := K.second_vector hT i hx.2 hm he hn hA w hw
  refine flux_proportional _ _ _ (K.connection i x) _ τ (K.slope j i x τ)
    hτ hν ?_ ht hw' (fun v hv => K.second_read j i x ht hb v (hw' v hv))
    (.inr ⟨_,K.primitive_read j i x⟩)
  rw [K.primitive_read,ContinuousAlternatingMap.smul_apply,ht,smul_zero]

theorem shield_flux_dense (hT : K.atlas.Transverse hr₁) (j : ℕ)
    {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 16) (i : J₀) {x : V} (hx : x ∈ interior hr i) :
    ∃ᶠ y in 𝓝 x, flux (Ω₁ i y) (K.correctionForm j i y) (K.primitive j i y)
      (fderiv ℝ (K.shield s i) y) = 0 := by
  have hn := dense_rank (sectionFN (F₁) K.waist) (C₁) K.J _ K.cuffs i x hx.2
  exact (hn.and_eventually ((interior_open hr i).eventually_mem hx)).mono fun y h =>
    K.shield_flux hT j hs hu i h.2 h.1

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
