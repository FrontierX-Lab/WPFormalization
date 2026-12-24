import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStrip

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

open Weak

theorem moment_measurable (i : J₀) : Measurable (K.moment i) := by
  let _ := actual_marking_countable hr₁
  have h := K.J.point_measurable hr₁ (sectionFN (F₁) K.waist) K.O _ K.cuffs i
  exact (measurable_pairMoment 0 t.succ).comp h

theorem moment_change (e : Arrow S₀) (x : V) (hx : x ∈ (Y₀).overlap e)
    (hs : x ∈ interior hr ((Y₀).source e)) :
    K.moment ((Y₀).source e) x = K.moment ((Y₀).target e) ((Y₀).arrow e x) := by
  obtain ⟨b,hi,hj,hb,he⟩ := source_arrow hr e hx
  have hu : x ∈ smoothOpen hr₁ b.i := hi.symm ▸ (show x ∈ smoothOpen hr₁ e.i from hs.2)
  have hm : K.moment b.i x = K.moment b.j ((Z₁).arrow b x) :=
    congrArg (pairMoment 0 t.succ) (moduli_overlap hr K.waist K.J K.O b hb hu)
  rw [hi,hj,he.self_of_nhds] at hm
  exact hm

theorem strip_change (e : Arrow S₀) (x : V) (hx : x ∈ (Y₀).overlap e) :
    x ∈ K.strip ((Y₀).source e) ↔ (Y₀).arrow e x ∈ K.strip ((Y₀).target e) := by
  have h := interior_on_arrow hr e x hx
  exact ⟨fun hu => ⟨h.mp hu.1,(K.moment_change e x hx hu.1) ▸ hu.2⟩,
    fun hv => ⟨h.mpr hv.1,(K.moment_change e x hx (h.mpr hv.1)).symm ▸ hv.2⟩⟩

theorem strip_pair (i : J₀) {x : V} (hx : x ∈ K.strip i) :
    Differentials (K.connection i) (K.bending i) x := by
  obtain ⟨m,hm,he⟩ := chart_lift hr K.waist K.J K.O K.plots i x hx.1.2
  refine K.atlas.forms_weak K.stable (Fin.succ_ne_zero t).symm hm he ?_
  have h := K.strip_active i hx
  unfold moment projection at h
  rw [Function.comp_apply,he.self_of_nhds] at h
  exact h

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
