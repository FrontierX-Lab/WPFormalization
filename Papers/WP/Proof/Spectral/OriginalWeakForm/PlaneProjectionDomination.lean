import Papers.WP.Proof.Spectral.OriginalWeakForm.ActualGradientLocalBounds

/-! Uniform pullback bounds for the quotient L² mass on any fixed compact
piece of the original upper half-plane coordinates. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Spectral.OriginalWeakForm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual quotient projection of the upper plane, totalized only for
arguments outside the open half-plane. -/
def planeProjection (p : Plane) : ActualPDE.Surface Γ := OrbitSurface.projection Γ (pointAtPlane p)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem measurable_planeProjection : Measurable (planeProjection Γ) :=
  (OrbitSurface.measurable_projection Γ).comp measurable_pointAtPlane

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem planeLift_eq_planeProjection {u : ActualPDE.Surface Γ → ℂ}
    {p : Plane} (hp : p ∈ upperPlane) : planeLift Γ u p = u (planeProjection Γ p) := by
  change 0 < p.2 at hp
  rw [planeLift, ActualPDE.zeroExtendedLift]
  rw [dite_eq_left (show 0 < (⟨p.1,p.2⟩ : ℂ).im from hp)]
  unfold planeProjection pointAtPlane
  rw [Complex.measurableEquivRealProd_symm_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hp]

private theorem map_actual_closedBall_le (o : ℍ) (r : ℝ) :
    ∃ N : ℕ, Measure.map (OrbitSurface.projection Γ) (volume.restrict (closedBall o r)) ≤
      (N : ℝ≥0∞) • OrbitSurface.area Γ := by
  obtain ⟨N,hN⟩ := exists_lintegral_lift_closedBall_le_quotient Γ o r
  refine ⟨N, Measure.le_iff.mpr fun K hK => ?_⟩
  let f := K.indicator (1 : OrbitSurface Γ → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hK
  have h := hN f hf
  rw [← lintegral_map hf (OrbitSurface.measurable_projection Γ), lintegral_indicator_one hK] at h
  change _ ≤ (N : ℝ≥0∞) * ∫⁻ q, K.indicator (1 : OrbitSurface Γ → ℝ≥0∞) q ∂OrbitSurface.area Γ at h
  rw [lintegral_indicator_one hK] at h
  exact h

/-- Lebesgue measure on a fixed compact plane region projects to a bounded
multiple of the actual quotient area. -/
theorem map_planeProjection_compact_le {K : Set Plane} (hK : IsCompact K) (hKU : K ⊆ upperPlane) :
    ∃ C : ℝ≥0, Measure.map (planeProjection Γ) (volume.restrict K) ≤
      (C : ℝ≥0∞) • ActualPDE.surfaceArea Γ := by
  let S := planeCoordinates ⁻¹' K
  let π := OrbitSurface.projection Γ
  let μ := (volume : Measure ℍ).restrict S
  have hS := isCompact_preimage_planeCoordinates hK hKU
  obtain ⟨R,hR⟩ := hS.isBounded.subset_closedBall UpperHalfPlane.I
  obtain ⟨N,hN⟩ := map_actual_closedBall_le Γ UpperHalfPlane.I R
  have hπ : Measure.map π μ ≤ (N : ℝ≥0∞) • OrbitSurface.area Γ :=
    (Measure.map_mono (Measure.restrict_mono hR le_rfl) (OrbitSurface.measurable_projection Γ)).trans hN
  obtain ⟨M,hM⟩ := (hS.image (UpperHalfPlane.continuous_im.pow 2)).bddAbove
  let c := Real.toNNReal M
  have hDensity : μ.withDensity heightSquared ≤ (c : ℝ≥0∞) • μ := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    have h := hM (mem_image_of_mem (fun z : ℍ => z.im ^ 2) hz)
    rw [show (c : ℝ≥0∞) = ENNReal.ofReal M from rfl]
    exact ENNReal.ofReal_le_ofReal h
  have he := measurePreserving_planeCoordinates
  have hMap : Measure.map planeCoordinates (μ.withDensity heightSquared) = volume.restrict K := by
    rw [← restrict_withDensity hS.measurableSet]
    change Measure.map planeCoordinates
      (((volume : Measure ℍ).withDensity heightSquared).restrict (planeCoordinates ⁻¹' K)) = _
    rw [← Measure.restrict_map he.measurable hK.measurableSet, he.map_eq,
      Measure.restrict_restrict hK.measurableSet, Set.inter_eq_left.mpr hKU]
  refine ⟨c * N, ?_⟩
  calc
    _ = Measure.map π (μ.withDensity heightSquared) := by
      rw [← hMap, Measure.map_map (measurable_planeProjection Γ) he.measurable]
      congr 1
      funext z
      simp [planeProjection, π]
    _ ≤ Measure.map π ((c : ℝ≥0∞) • μ) := Measure.map_mono hDensity (OrbitSurface.measurable_projection Γ)
    _ ≤ ((c * N : ℝ≥0) : ℝ≥0∞) • ActualPDE.surfaceArea Γ := by
      rw [Measure.map_smul _ (OrbitSurface.measurable_projection Γ).aemeasurable]
      rw [ENNReal.coe_mul, ENNReal.coe_natCast, mul_smul]
      refine Measure.le_iff.mpr fun U hU => ?_
      simp only [ActualPDE.surfaceArea, Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul_right (Measure.le_iff.mp hπ U hU) _

end WP.V5.Spectral.OriginalWeakForm
