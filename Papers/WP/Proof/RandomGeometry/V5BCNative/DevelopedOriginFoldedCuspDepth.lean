import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafHorocycles
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCuspDepthJoint

/-! Above its true horocycle, a physical fold has exactly the original
log-height clipping displacement used for the developed leaf estimate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.CuspFourier WP.V5.Spectral.ActualFilledNormal

/-- The true physical distance to the retained core equals the logarithm
of the height in the actual folded chart, at any point of a real
leaf above its original unit horocycle. -/
theorem finiteOrigin_unit_cusp_depth_at_folded_leaf
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (i : Fin (t.val.1.numLeaves+1)) (z : ℍ) (hz : 1 ≤ z.im) :
    let R := F.realize t
    let D := R.geometry.atlas.chart (R.leafLabels i).val
    finiteOriginUnitCuspDepth F t (D • z) = Real.log z.im := by
  intro R D
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  have hFiniteArea : WP.Geometry.HyperbolicModel.OrbitSurface.area Δ univ ≠ ⊤ := by
    have hMP := WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving Γ R.cusps.lift
    have h := hMP.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
    rw [preimage_univ] at h
    exact h.symm ▸ (finiteCofiniteGroup F t).property.2
  let : Finite (ParabolicCuspClass Δ) :=
    finite_parabolicCuspClass Δ hFiniteArea
  let : Fintype (ParabolicCuspClass Δ) := Fintype.ofFinite _
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
  let T := WP.V5.Brownian.originalSphereUnitCuspProjection Δ
  let j : Fin (t.val.1.numLeaves+2) := ⟨i.val,by omega⟩
  let A := R.cusps.atlas.scaling (R.cusps.labels j)
  let a : primitiveParabolics Δ := ⟨R.cusps.atlas.generator (R.cusps.labels j),
    atlas_generator_primitive Δ R.cusps.atlas (R.cusps.labels j)⟩
  have hA := atlas_generator_signed_frame Δ R.cusps.atlas (R.cusps.labels j)
  have hCore := WP.V5.Brownian.original_sphere_unit_cusp_projection_range_subset_outside Δ A a hA
  let q := A⁻¹ • (D • z)
  have hq : q.im = z.im := by
    have he := actual_finite_leaf_cusp_frame_height_eq t R i (D • z)
    change q.im = (D⁻¹ • (D • z)).im at he
    rwa [inv_smul_smul] at he
  let u : ℍ := ⟨⟨z.re,1⟩,by norm_num⟩
  have hu : projection Γ (D • u) ∈ cuspUnitHorocycle R.cusps j := by
    rw [←finite_leaf_actual_unit_horocycle t R i]
    exact ⟨z.re,rfl⟩
  have hFoot : π (D • u) ∈ range T :=
    actual_labelled_unit_horocycle_mem_retained_core R.cusps R.cusps.lift j (D • u) hu
  rw [finiteOrigin_unit_cusp_depth_eq_infDist]
  change Metric.infDist (π (D • z)) (range T) = Real.log z.im
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem hFoot).trans ((WP.Geometry.HyperbolicModel.OrbitSurface.dist_projection_le Δ _ _).trans_eq ?_)
    rw [(isometry_smul ℍ D).dist_eq,UpperHalfPlane.dist_of_re_eq (show z.re = u.re from rfl),
      Real.dist_eq,show u.im = 1 from rfl,Real.log_one,sub_zero,abs_of_nonneg (Real.log_nonneg hz)]
  · apply (Metric.le_infDist ⟨_,hFoot⟩).mpr
    intro y hy
    have hY := actual_unit_cusp_log_height_le_dist_outside Δ A a.val hA q y (hCore hy)
    change Real.log q.im ≤ dist (π (A • q)) y at hY
    rwa [hq,show A • q = D • z from smul_inv_smul A _] at hY

end WP.V5.Brownian.BC
