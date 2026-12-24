import Papers.WP.Proof.Geometry.ActualFilledNormal.LiftOldCurve
import Papers.WP.Proof.Geometry.ActualFilledNormal.UpstairsPolygonApproximation
import Papers.WP.Proof.Geometry.ActualFilledNormal.OldCompactBorel

/-! Exact countable computation of the physical distance between two old
representatives in the actual completed conformal surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Geometry.ConformalNormal

local instance exactLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance exactLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

/-- The reverse bound uses short physical cap detours, exact lifted length,
and legitimate weighted polygonal approximation on the original cover. -/
theorem groupCountablePolygonCost_le_intrinsicEDist (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (anchors : ℕ → ℍ) (hDense : DenseRange anchors) (z w : ℍ) :
    groupCountablePolygonCost Γ l anchors z w ≤ intrinsicEDist (groupActualWeight l.group)
      (oldCompactProjection Γ l z) (oldCompactProjection Γ l w) := by
  unfold intrinsicEDist
  refine le_iInf fun γ => le_iInf fun hγ => le_iInf fun h0 => le_iInf fun h1 => ?_
  have hOld0 : γ 0 ∈ range (oldPoint l.group) := h0.symm ▸ mem_range_self _
  have hOld1 : γ 1 ∈ range (oldPoint l.group) := h1.symm ▸ mem_range_self _
  let L := curveLength (groupActualWeight l.group) γ
  have hApprox (ε : ℝ) (hε : 0 < ε) :
      groupCountablePolygonCost Γ l anchors z w ≤ L + ENNReal.ofReal ε := by
    obtain ⟨β,hβ,hβ0,hβ1,hOld,hβL⟩ :=
      exists_group_old_curve_near_filled_length l.group γ hγ hOld0 hOld1 hε
    obtain ⟨b,α,hα,hu,ha,hb,hLength⟩ :=
      exists_group_lift_old_curve_length l.group β hβ hOld z w (hβ0.trans h0) (hβ1.trans h1)
    have hPoly := groupCountablePolygonCost_le_upstairs_curve Γ l anchors hDense z w b α hα hu ha hb
    exact (hPoly.trans_eq hLength).trans hβL
  have hT : Tendsto (fun ε : ℝ => L + ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 L) := by
    have hc : Continuous (fun ε : ℝ => L + ENNReal.ofReal ε) :=
      continuous_const.add ENNReal.continuous_ofReal
    have hAt : Tendsto (fun ε : ℝ => L + ENNReal.ofReal ε) (𝓝 (0 : ℝ)) (𝓝 (L + ENNReal.ofReal 0)) :=
      hc.continuousAt
    have hRight : Tendsto (fun ε : ℝ => L + ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 (L + ENNReal.ofReal 0)) :=
      hAt.mono_left nhdsWithin_le_nhds
    simpa only [ENNReal.ofReal_zero,add_zero] using hRight
  have hA : ∀ᶠ ε : ℝ in 𝓝[>] 0, groupCountablePolygonCost Γ l anchors z w ≤ L + ENNReal.ofReal ε :=
    eventually_mem_nhdsWithin.mono hApprox
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hT hA

theorem groupCountablePolygonCost_eq_intrinsicEDist (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (anchors : ℕ → ℍ) (hDense : DenseRange anchors) (z w : ℍ) :
    groupCountablePolygonCost Γ l anchors z w = intrinsicEDist (groupActualWeight l.group)
      (oldCompactProjection Γ l z) (oldCompactProjection Γ l w) :=
  le_antisymm (groupCountablePolygonCost_le_intrinsicEDist Γ l anchors hDense z w)
    (group_intrinsicEDist_le_countablePolygonCost Γ l anchors z w)

end WP.V5.Spectral.ActualFilledNormal
