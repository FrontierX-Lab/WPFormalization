import Papers.WP.Proof.Local.RecordedChildLifetime
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalRerootNormalizedHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteContourSpliceClocks

/-! The genuine finite angular reroot on every physical grid corner, in the
same normalization as the independent-phase weak limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Topology unitInterval NNReal

namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot

local instance : MeasurableSpace C(I, ℝ) := borel _
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

theorem radialScale_read (t : FiniteTree) (x : ℝ) :
    radialScale (finiteNormalizedContourHeight t) x =
      originalBCContourHeightScale⁻¹ * finiteNormalizedRealContourHeight t x := rfl

theorem radialScale_rooted (t : FiniteTree) :
    radialScale (finiteNormalizedContourHeight t) ∈ rootedUnitContourLifetimes := by
  obtain ⟨h0,h1,hpos⟩ := finiteNormalizedRealContourHeight_rooted t
  refine ⟨?_,?_,fun x hx => ?_⟩
  · rw [radialScale_read,h0,mul_zero]
  · rw [radialScale_read,h1,mul_zero]
  · rw [radialScale_read]
    exact mul_nonneg (inv_nonneg.mpr originalBCContourHeightScale_pos.le) (hpos x hx)

theorem markedForest_recode (μ : ProbabilityMeasure I)
    (h : Tendsto (leafProbability finiteNormalizedContourHeight) atTop
      (𝓝 (normalizedExcursionRadialBridgeLaw.map physicalScale))) :
    Tendsto (fun k => (μ.prod (markedForest k)).map
      (fun z => physicalReroot z.1 (recordedHeight k z.2)))
      atTop (𝓝 (normalizedExcursionRadialBridgeLaw.map physicalScale)) :=
  markedForest_reroot_tendsto μ h radialScale_rooted

private lemma scale_interval (e : C(ℝ, ℝ)) (x y c : ℝ) (hc : 0 < c) :
    c * intervalLabelCost (fun u => c⁻¹ * e u) x y = intervalLabelCost e x y := by
  let S := uIcc x y
  let T := (e : ℝ → ℝ) '' S
  let g := fun u : ℝ => c⁻¹ * u
  have ht : IsCompact T := isCompact_uIcc.image e.continuous
  have hg : Continuous g := continuous_const.mul continuous_id
  have hm := ht.sInf_mem (nonempty_uIcc.image _)
  have hu : g (sInf T) ∈ g '' T := mem_image_of_mem g hm
  have he : sInf (g '' T) = g (sInf T) := by
    refine le_antisymm (csInf_le (ht.image hg).bddBelow hu) (le_csInf ⟨_,hu⟩ ?_)
    rintro _ ⟨z,hz,rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le ht.bddBelow hz) (by positivity)
  change c * (c⁻¹ * e x + c⁻¹ * e y - 2 * sInf ((g ∘ e) '' S)) =
    e x + e y - 2 * sInf T
  rw [image_comp]
  change c * (c⁻¹ * e x + c⁻¹ * e y - 2 * sInf (g '' T)) = _
  rw [he]
  unfold g
  field_simp

theorem physicalReroot_read (t : FiniteTree) (r s : I) :
    physicalReroot r (finiteNormalizedContourHeight t) s =
      recodeUnitContourLifetime r (finiteNormalizedRealContourHeight t) s := by
  change originalBCContourHeightScale *
      recodeUnitContourLifetime r (radialScale (finiteNormalizedContourHeight t)) s = _
  rw [recodeUnitContourLifetime_apply_mem _ _ _ (radialScale_rooted t),
    recodeUnitContourLifetime_apply_mem _ _ _ (finiteNormalizedRealContourHeight_rooted t),
    rerootedUnitContourLifetime,rerootedUnitContourLifetime,rotatedUnitContourLabels_apply,
    rotatedUnitContourLabels_apply]
  exact scale_interval (finiteNormalizedRealContourHeight t) _ _ _ originalBCContourHeightScale_pos

theorem reroot_grid (t : FiniteTree) (k : ℕ) (r : PhysicalContourRank t)
    (hr : afterLeafSuccessorsVertices t.1 k (physicalContourIndexedDart t r).1 = .inl ())
    (i : PhysicalContourRank (physicalLeafReroot t k)) :
    finiteNormalizedContourHeight (physicalLeafReroot t k) (contourGridPhase i) =
      physicalReroot (contourGridPhase r) (finiteNormalizedContourHeight t) (contourGridPhase i) :=
  (finiteNormalizedContourHeight_reroot_grid t k r hr i).trans (physicalReroot_read _ _ _).symm

end WP.V5.Brownian.BC.SelectedChildJoint
