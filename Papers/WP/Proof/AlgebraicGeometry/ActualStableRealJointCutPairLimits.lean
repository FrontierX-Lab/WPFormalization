import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairSource
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckExists
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckAway

/-! The pair moment vanishes precisely at the collision in the stable chart. -/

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

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)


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


theorem collision_pair (F : ClassicalFNCoordinates (D₁) 0)
  (O : OrbifoldMeasureCharts (P₁) F (M₁) (C₁) (ν₁))
  (J : Identification g (C₁)) (hJ : PairReads hr₁ J)
  (i : Index (families hr₁)) {x : RealModel (WP.dimension g (n + 1))}
    (hx : complexify d₀ x ∈ (source hr i).coordinates.domain)
    (t : Fin n) (hz : (sectionAt hr t).coord i x = 0) :
    Tendsto (pairMoment 0 t.succ ∘ J.point hr₁ F O i) (𝓝[smoothOpen hr₁ i] x) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · exact Eventually.of_forall fun y => ha.trans_le (pairMoment_bounds _ _ _).1
  have hb : 0 < min a 1 := lt_min ha zero_lt_one
  filter_upwards [(Surface.Realizable.collision_short hr i hx t hz hb).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hs
  obtain ⟨ρ, hu, he⟩ := hJ ((domains hr₁).curve i (complexify d₀ y)) hs.2
  obtain ⟨c, d, hp, hl⟩ := hy hs.2 ρ hu
  change pairMoment 0 t.succ (J.point hr₁ F O i y) < a
  rw [J.point_eq hr₁ F O hs, he]
  apply lt_of_lt_of_le _ (min_le_left a 1)
  apply (pairMoment_lt 0 t.succ ρ (min_le_right a 1)).mpr
  refine ⟨_, _, ⟨c, Or.inl rfl⟩, ⟨d, Or.inl rfl⟩, hp.ne', ?_⟩
  nlinarith only [hp, hl, hl.trans_le (min_le_right a 1)]

theorem away_pair (F : ClassicalFNCoordinates (D₁) 0)
  (O : OrbifoldMeasureCharts (P₁) F (M₁) (C₁) (ν₁))
  (J : Identification g (C₁)) (hJ : PairReads hr₁ J)
  (i : Index (families hr₁)) {x : RealModel (WP.dimension g (n + 1))}
    (hx : complexify d₀ x ∈ (source hr i).coordinates.domain)
    (t : Fin n) (hz : (sectionAt hr t).coord i x ≠ 0) :
    ∃ ε > 0, ∀ᶠ y in 𝓝[smoothOpen hr₁ i] x, ε ≤ (pairMoment 0 t.succ ∘ J.point hr₁ F O i) y := by
  obtain ⟨r, hr', hl⟩ := Surface.Realizable.away_positive hr i hx t hz
  refine ⟨min 1 (r ^ 2 / 2), by positivity, ?_⟩
  filter_upwards [hl.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hs
  obtain ⟨ρ, hu, he⟩ := hJ ((domains hr₁).curve i (complexify d₀ y)) hs.2
  change _ ≤ pairMoment 0 t.succ (J.point hr₁ F O i y)
  rw [J.point_eq hr₁ F O hs, he]
  apply (pairMoment_iff 0 t.succ ρ (min_le_left _ _)).mpr
  intro a b ha hb
  have hb' := hy hs.2 ρ hu ha hb
  exact Or.inr ((min_le_right _ _).trans (by gcongr))

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
