import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSecondWaist

/-! Retain the principal label and both index witnesses in the two-waist chart. -/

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

theorem second_based_waist (i : J₀) {x : V} (hx : x ∈ smoothOpen hr₁ i)
    {m : V → X₁} (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, K.projection i y = π₁ (m y))
    (ha : K.moment i x < turnRadius ^ 2 / 2)
    (w : Outside.curves (P₁) 0 t.succ) (hw : Outside.distance (m x) w.val ≤ 1 / 8) :
    ∃ (D : ReferencePants (G₁) (P₁) g) (B : ClassicalFNCoordinates D 0)
      (k l : Fin d₀), ContDiffAt ℝ 1 (coords B ∘ m) x ∧
      (∀ v u, K.N.metrics.curvature 0 i x ![v, u] = cuffPairing B m x v u) ∧
      K.moment i =ᶠ[𝓝 x] waistMoment k ∘ (coords B ∘ m) ∧ Lw m w = cuff D l ∘ m ∧
      l ≠ k ∧ BasedWaist D k 0 t.succ ∧ cuff D k (m x) < turnRadius := by
  have hg : K.moment i =ᶠ[𝓝 x] (fun y => pairMoment 0 t.succ (π₁ (m y))) :=
    he.mono fun _ h => congrArg (pairMoment 0 t.succ) h
  rw [hg.self_of_nhds] at ha
  obtain ⟨E, j, _, hj, hL⟩ := active_frame hr₁ K.stable (Fin.succ_ne_zero t).symm (m x) ha
  obtain ⟨D, k, hk, hd, hs⟩ := Outside.full_pants E j hj (m x) (hL.trans_le (min_le_left _ _))
  obtain ⟨l, hl⟩ := hs w (hw.trans_lt (by norm_num))
  obtain ⟨F⟩ := Leading.Fixed.exists_chart
    (S := Leading.Fixed.mk g (n + 1) hr₁ 0 (fun _ => le_rfl)) D
  obtain ⟨B, hc, hb⟩ := K.marked_plots i hx hm he 1 D F
  have hv : (mv 1) ∘ m = m := funext fun _ => (C₁).action.one_smul _
  rw [hv] at hc hb
  have hh : cuff D k (m x) < turnRadius := by
    rw [← Outside.distance_cuff, hd, Outside.distance_cuff]
    exact hL
  refine ⟨D, B, k, l, hc, hb, hg.trans (moment_site hr₁ K.stable hk B hh hc), ?_, ?_, hk, hh⟩
  · funext y
    exact hl ▸ (Outside.distance_cuff D l (m y))
  rintro rfl
  exact Outside.different hk w hl

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
