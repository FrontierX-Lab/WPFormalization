import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRateDepth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckNode
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairLimits

/-! Quantitative control of the physical collision moment in an arbitrary smooth metric. -/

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


attribute [local instance] finiteType

theorem collision_log_bound (F : ClassicalFNCoordinates (D₁) 0)
  (O : OrbifoldMeasureCharts (P₁) F (M₁) (C₁) (ν₁))
  (J : Identification g (C₁)) (hJ : PairReads hr₁ J)
  (i : Index (families hr₁)) {x : RealModel (WP.dimension g (n + 1))}
    (hx : complexify d₀ x ∈ (source hr i).coordinates.domain)
    (t : Fin n) (hz : (sectionAt hr t).coord i x = 0)
    (w : Collision.Weight (Descent.exception (markedProjection hr) t)) :
    ∀ᶠ y in 𝓝 x, y ∈ smoothOpen hr₁ i →
      pairMoment 0 t.succ (J.point hr₁ F O i y) *
        (-Real.log (w.squared (sectionAt hr t) i y)) ^ 2 ≤ 32 * Real.pi ^ 4 := by
  obtain ⟨c,hc,hh⟩ := Surface.Realizable.collision_radius hr i hx t hz
  have ho := ((realDiagram (arrows hr)).chartOpen i).mem_nhds
    (show x ∈ (realDiagram (arrows hr)).chart i from hx)
  have hs := ((sectionAt hr t).smooth i).continuousOn.continuousAt ho
  have hw := (w.smooth i).continuousOn.continuousAt ho
  have hu := (w.smooth_sq (sectionAt hr t) i).continuousOn.continuousAt ho
  have h₁ : w.squared (sectionAt hr t) i x < 1 := by simp [Collision.Weight.squared,hz]
  have hl : ‖(sectionAt hr t).coord i x‖ ^ 2 < c ^ 4 * w.value i x := by
    rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_pos (by positivity) (w.positive i x hx)
  filter_upwards [ho,hh,hu.eventually (gt_mem_nhds h₁),
    (hs.norm.pow 2).eventually_lt (continuousAt_const.mul hw) hl] with y ho' hy hu' hl' hy'
  have hn : (sectionAt hr t).coord i y ≠ 0 := section_smooth_ne hr i ho' t hy'.2
  let d := -Real.log (w.squared (sectionAt hr t) i y)
  have hd : 0 < d := neg_pos.mpr (Real.log_neg (w.positive_sq _ ho' hn) hu')
  let S := d / (4 * Real.pi)
  have he := disk_depth (norm_pos_iff.mpr hn) (w.positive i y ho') hc hl'
  obtain ⟨ρ,hu₀,hj⟩ := hJ ((domains hr₁).curve i (complexify d₀ y)) hy'.2
  obtain ⟨u,v,hp,hL⟩ := hy S (by unfold S; positivity) he hy'.2 ρ hu₀
  rw [J.point_eq hr₁ F O hy',hj]
  refine collision_decay hd (pairMoment_bounds _ _ _).2 (S := S) rfl ?_
  intro b hb hb'
  apply (pairMoment_lt 0 t.succ ρ hb).mpr
  refine ⟨_,_,⟨u,Or.inl rfl⟩,⟨v,Or.inl rfl⟩,hp.ne',?_⟩
  exact lt_of_le_of_lt (by gcongr) hb'

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
