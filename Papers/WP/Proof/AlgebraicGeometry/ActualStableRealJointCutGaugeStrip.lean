import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeRotation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakPairDense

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

def strip (i : J₀) := {x | x ∈ interior hr i ∧ K.moment i x < a / 2}

theorem band (i : J₀) {x : V} (hx : x ∈ interior hr i) :
    (∀ᶠ y in 𝓝 x, a ≤ K.moment i y) ∨ ContDiffAt ℝ 1 (K.moment i) x := by
  obtain ⟨m,hm,he⟩ := chart_lift hr K.waist K.J K.O K.plots i x hx.2
  have h := active_band hr₁ K.stable (Fin.succ_ne_zero t).symm K.small hm
    (μ := K.moment i) (he.mono fun _ hy => congrArg (pairMoment 0 t.succ) hy)
    (θ := 0) (H := 0) (fun _ => ⟨continuousAt_const,continuousAt_const⟩)
  exact h.imp id And.left

theorem strip_smooth (i : J₀) {x : V} (hx : x ∈ K.strip i) :
    ContDiffAt ℝ 1 (K.moment i) x :=
  (K.band i hx.1).resolve_left fun h =>
    (hx.2.trans (half_lt_self K.positive)).not_ge h.self_of_nhds

theorem strip_open (i : J₀) : IsOpen (K.strip i) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem ((interior_open hr i).mem_nhds hx.1)
    ((K.strip_smooth i hx).continuousAt (Iio_mem_nhds hx.2))

theorem off_strip (i : J₀) {x : V} (hx : x ∈ interior hr i) (ho : x ∉ K.strip i) :
    ∀ᶠ y in 𝓝 x, a / 4 ≤ K.moment i y := by
  have hp := K.positive
  rcases K.band i hx with h|h
  · exact h.mono fun y hy => le_trans (by linarith) hy
  have hh : a / 2 ≤ K.moment i x := not_lt.mp fun h' => ho ⟨hx,h'⟩
  exact (h.continuousAt.eventually (Ioi_mem_nhds (by linarith :
    a / 4 < K.moment i x))).mono fun _ hy => hy.le

theorem strip_active (i : J₀) {x : V} (hx : x ∈ K.strip i) :
    K.moment i x < turnRadius ^ 2 / 2 :=
  hx.2.trans_le (le_trans (half_le_self K.positive.le)
    (K.small.trans (by nlinarith [turnRadius_pos])))

theorem moment_pos (i : J₀) {x : V} (hx : x ∈ interior hr i) :
    0 < K.moment i x := by
  by_cases h : K.moment i x < a / 2
  · obtain ⟨m,hm,he⟩ := chart_lift hr K.waist K.J K.O K.plots i x hx.2
    have hh := K.strip_active i ⟨hx,h⟩
    have he' : K.moment i x = pairMoment 0 t.succ (forgetMarking (P₁) 0 (m x)) :=
      congrArg (pairMoment 0 t.succ) he.self_of_nhds
    rw [he'] at hh ⊢
    obtain ⟨D,j,⟨F⟩,hi,hl⟩ := active_frame hr₁ K.stable (Fin.succ_ne_zero t).symm (m x) hh
    have hp : 0 < cuff D j (m x) := by
      rw [← chart_length F]
      exact (F.chart _).property _
    rw [(active_read hr₁ K.stable F hi _ hl).1]
    positivity
  exact lt_of_lt_of_le (half_pos K.positive) (not_lt.mp h)

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
