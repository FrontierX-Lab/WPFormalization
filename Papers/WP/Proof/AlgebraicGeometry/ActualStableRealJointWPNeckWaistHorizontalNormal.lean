import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHorizontalBand
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHorizontalSecond
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeShieldFlux

/-! The barrier normal lies in the span of common second-waist directions. -/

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

def secondNormals (i : J₀) (x : V) : Set (V →L[ℝ] ℝ) :=
  {ν | ∃ τ : V, τ ≠ 0 ∧ ν τ = 0 ∧ fderiv ℝ (K.moment i) x τ = 0 ∧
    K.connection i x ![τ] = 0 ∧
    (∀ v, ν v = 0 → (Ω₁ i x) ![τ, v] = 0) ∧
    (∀ v, K.bending i x ![τ, v] = 0) ∧
    unitAngle S i x ![τ] = 0 ∧ ∀ v, unitBend S i x ![τ, v] = 0}

theorem shield_span (hT : K.atlas.Transverse hr₁) {s : ℝ} (hs : 0 < s)
    (hu : s ≤ 1 / 16) (hδ : 2 * s ≤ δ)
    (hx : x ∈ collar S i) (hn : liouville (Ω₁ i x) ≠ 0) :
    fderiv ℝ (K.shield s i) x ∈ Submodule.span ℝ (secondNormals S i x) := by
  obtain ⟨m, hm, he⟩ := chart_lift hr K.waist K.J K.O K.plots i x hx.1.1.2
  have hf : K.shield s i =ᶠ[𝓝 x] fun y => Outside.avoid 0 t.succ (rise s) (π₁ (m y)) :=
    he.mono fun _ hy => congrArg (Outside.avoid 0 t.succ (rise s)) hy
  rw [hf.fderiv_eq]
  refine Outside.avoid_span (D₁) 0 t.succ hs (by linarith) hm _ ?_
  intro w _ hw
  exact second_vector S hT i hx.2 hm he hn (K.strip_active i hx.1) w
    (by linarith) (hw.trans_le hδ)

theorem radial_normal (hx : x ∈ collar S i) {ν : V →L[ℝ] ℝ}
    (hν : ν ∈ secondNormals S i x) :
    ∃ τ : V, τ ≠ 0 ∧ ν τ = 0 ∧ K.connection i x ![τ] = 0 ∧
      (∀ ψ, radial S ψ i x ![τ] = 0) ∧
      ∀ ρ, ContDiff ℝ 1 ρ → ∀ c v, ν v = 0 → radialLevel S ρ c i x ![τ, v] = 0 := by
  obtain ⟨τ, hτ, h₀, hμ, ht, hΩ, hb, hu, hu'⟩ := hν
  refine ⟨τ, hτ, h₀, ht, ?_, ?_⟩
  · intro ψ
    rw [radial, blendOne, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, ht, hu, smul_zero, smul_zero, add_zero]
  intro ρ hρ c v hv
  obtain ⟨h, h'⟩ := blend_direction _ _ _ _ (bandWeight K ρ i x) _
    (band_speed ρ hρ hx.1 hμ) (ht.trans hu.symm) hb hu'
  have hθ : radial S ρ i x ![τ] = 0 := h.trans ht
  have hB : radialBend S ρ i x ![τ, v] = 0 := h' v
  rw [radialLevel, frozen, levelForm, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    hΩ v hv, hB, smul_zero, realModelOneWedge_apply, Fin.sum_univ_two]
  have ha : (0 : Fin 2).removeNth ![τ, v] = ![v] := by funext r; fin_cases r; rfl
  have hd : (1 : Fin 2).removeNth ![τ, v] = ![τ] := by funext r; fin_cases r; rfl
  simp [ha, hd, hθ, hμ]

end Cycles.HorizontalPatch

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
