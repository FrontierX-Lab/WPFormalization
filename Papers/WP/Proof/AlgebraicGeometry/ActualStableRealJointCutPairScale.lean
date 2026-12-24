import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairLimits
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairCompact
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCapOff

/-! One comparison scale for every marked collision and every source chart. -/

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

theorem pair_scale (F : ClassicalFNCoordinates (D₁) 0)
    (O : OrbifoldMeasureCharts (P₁) F (M₁) (C₁) (ν₁))
    (J : Identification g (C₁)) (hJ : PairReads hr₁ J) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (b : Fin (finite hr).choose) (t : Fin n),
      ∀ y ∈ ((V₀).piece b).realSupport, y ∈ smoothOpen hr₁ ((V₀).piece b).target →
        let s := (W₀ t).squared (sectionAt hr t) ((V₀).piece b).target y
        let m := pairMoment 0 t.succ (J.point hr₁ F O ((V₀).piece b).target y)
        (s < ε → m < a) ∧ (m < ε → s < a) := by
  apply eventually_all.mpr
  intro b
  apply eventually_all.mpr
  intro t
  let u := (V₀).piece b
  let i := u.target
  let s := (W₀ t).squared (sectionAt hr t) i
  let m := pairMoment 0 t.succ ∘ J.point hr₁ F O i
  have hc (x) (hx : x ∈ u.realSupport) : ContinuousAt s x :=
    ((W₀ t).smooth_sq (sectionAt hr t) i).continuousOn.continuousAt
      (((Y₀).chartOpen i).mem_nhds (u.inside hx))
  have he := compact_small (a := a) (S := smoothOpen hr₁ i) u.compactReal s m
  have hm := compact_small (a := a) (S := smoothOpen hr₁ i) u.compactReal m s
  have hs (x) (hx : x ∈ u.realSupport) : (∀ᶠ y in 𝓝[smoothOpen hr₁ i] x, m y < a) ∨
      ∃ r > 0, ∀ᶠ y in 𝓝[smoothOpen hr₁ i] x, r ≤ s y := by
    by_cases h : (sectionAt hr t).coord i x = 0
    · exact Or.inl ((collision_pair hr F O J hJ i (u.inside hx) t h).eventually
        (gt_mem_nhds ha))
    have hp : 0 < s x := (W₀ t).positive_sq _ (u.inside hx) h
    exact Or.inr ⟨s x / 2, half_pos hp, ((hc x hx).eventually
      (le_mem_nhds (half_lt_self hp))).filter_mono nhdsWithin_le_nhds⟩
  have ht (x) (hx : x ∈ u.realSupport) : (∀ᶠ y in 𝓝[smoothOpen hr₁ i] x, s y < a) ∨
      ∃ r > 0, ∀ᶠ y in 𝓝[smoothOpen hr₁ i] x, r ≤ m y := by
    by_cases h : (sectionAt hr t).coord i x = 0
    · have hz : s x = 0 := by simp [s, Collision.Weight.squared, h]
      exact Or.inl (((hc x hx).eventually (gt_mem_nhds (hz.trans_lt ha))).filter_mono
        nhdsWithin_le_nhds)
    exact Or.inr (away_pair hr F O J hJ i (u.inside hx) t h)
  filter_upwards [he hs, hm ht] with ε h h' y hy hy'
  exact ⟨h y hy hy', h' y hy hy'⟩

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
