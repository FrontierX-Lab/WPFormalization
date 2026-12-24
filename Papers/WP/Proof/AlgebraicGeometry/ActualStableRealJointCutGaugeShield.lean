import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStripMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideSpan
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideLimit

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

def shield (s : ℝ) (i : J₀) (x : V) :=
  Outside.avoid 0 t.succ (rise s) (K.projection i x)

theorem shield_change (s : ℝ) (e : Arrow S₀) (x : V)
    (hx : x ∈ (Y₀).overlap e) (hs : x ∈ interior hr ((Y₀).source e)) :
    K.shield s ((Y₀).source e) x = K.shield s ((Y₀).target e) ((Y₀).arrow e x) := by
  obtain ⟨b,hi,hj,hb,he⟩ := source_arrow hr e hx
  have hu : x ∈ smoothOpen hr₁ b.i := hi.symm ▸ (show x ∈ smoothOpen hr₁ e.i from hs.2)
  have hm : K.shield s b.i x = K.shield s b.j ((Z₁).arrow b x) :=
    congrArg (Outside.avoid 0 t.succ (rise s)) (moduli_overlap hr K.waist K.J K.O b hb hu)
  rw [hi,hj,he.self_of_nhds] at hm
  exact hm

theorem shield_limit {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hp : ∀ k, 0 < b k)
    (i : J₀) (x : V) : Tendsto (fun j => K.shield (b j) i x) atTop (𝓝 1) :=
  Outside.avoid_limit (D₁) 0 t.succ hb hp (K.projection i x)

theorem shield_regular {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 4)
    (i : J₀) {x : V} (hx : x ∈ interior hr i) :
    ContDiffAt ℝ 1 (K.shield s i) x ∧ ‖K.shield s i x‖ ≤ 1 := by
  obtain ⟨m,hm,he⟩ := chart_lift hr K.waist K.J K.O K.plots i x hx.2
  have hf : K.shield s i =ᶠ[𝓝 x] fun y => Outside.avoid 0 t.succ (rise s) (π₁ (m y)) :=
    he.mono fun _ hy => congrArg (Outside.avoid 0 t.succ (rise s)) hy
  have h := Outside.avoid_regular (D₁) 0 t.succ hs hu hm
  exact ⟨h.1.congr_of_eventuallyEq hf,hf.self_of_nhds.symm ▸ h.2⟩

theorem shield_span {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 16)
    (i : J₀) {x : V} {m : V → X₁} (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, K.projection i y = π₁ (m y)) (U : Set (V →L[ℝ] ℝ))
    (h : ∀ w : Outside.curves (P₁) 0 t.succ, Outside.distance (m x) w.val ≤ 1 / 8 →
      fderiv ℝ (Lw m w) x ∈ U) : fderiv ℝ (K.shield s i) x ∈ Submodule.span ℝ U := by
  have hf : K.shield s i =ᶠ[𝓝 x] fun y => Outside.avoid 0 t.succ (rise s) (π₁ (m y)) :=
    he.mono fun _ hy => congrArg (Outside.avoid 0 t.succ (rise s)) hy
  rw [hf.fderiv_eq]
  exact Outside.avoid_span (D₁) 0 t.succ hs (by linarith) hm U
    (fun w _ hh => h w (hh.le.trans (by linarith)))

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
