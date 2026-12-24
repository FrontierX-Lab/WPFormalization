import Papers.WP.Proof.Geometry.MeasuredScaling.CompactBounds
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualIntermediateRootedGP

/-! The actual intermediate WP trimming uses the same original carrier and
the same root as the unit-mass readout in Y.13. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory WP.V5.MeasuredGeometry
open scoped ENNReal NNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

/-- Rescaling the original unit-mass trimmed WP surface gives the literal
unnormalized intermediate WP readout. The isometry is the identity on the
trimmed ambient quotient augmented by its raw area root. -/
theorem actual_intermediate_wp_trim_rescaled
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Fintype (ParabolicCuspClass Γ)] (o : OrbitSurface Γ)
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) (L s : ℝ) (hL : 0 < L) (hs : 0 < s) :
    let X := originalSphereScaledTrimPointedMeasured Γ o hArea s hs
    let b := ((vWP * L ^ 4)⁻¹).toNNReal * (OrbitSurface.area Γ univ).toNNReal
    RootedMeasuredIsometry
      (scaledIntermediateTrimPointedMeasured Γ o hArea L hL).toPointedMeasured
      (scaleCompact X (L⁻¹ / s) (div_pos (inv_pos.mpr hL) hs) b).toPointedMeasured := by
  intro X b
  let U := (scaledIntermediateTrimPointedMeasured Γ o hArea L hL).toPointedMeasured
  let V := (scaleCompact X (L⁻¹ / s) (div_pos (inv_pos.mpr hL) hs) b).toPointedMeasured
  let e : U ≃ V := Equiv.refl (originalSphereTrimCarrier Γ o)
  have he : Isometry e := by
    apply Isometry.of_dist_eq
    intro x y
    let d : originalSphereTrimCarrier Γ o → originalSphereTrimCarrier Γ o → ℝ := dist
    change (L⁻¹ / s) * (s * d x y) = L⁻¹ * d x y
    field_simp
  refine ⟨⟨e, he⟩, rfl, ?_⟩
  have hMap : Measure.map (id : U → U) U.measure = U.measure := Measure.map_id
  change Measure.map (id : U → U) U.measure = V.measure
  rw [hMap]
  let A := OrbitSurface.area Γ
  let c := ((vWP * L ^ 4)⁻¹).toNNReal
  let T := originalSphereTrimProjection Γ o
  have hT := original_sphere_trim_projection_measurable Γ o
  have hA₀ : A univ ≠ 0 :=
    (WP.Geometry.HyperbolicModel.CompleteFiniteType.actual_area_positive Γ).ne'
  change ((c : ℝ≥0∞) • A).map T =
    (b : ℝ≥0∞) • ((1 : ℝ≥0∞) • (((A univ)⁻¹ • A).map T))
  rw [one_smul, Measure.map_smul _ hT.aemeasurable, Measure.map_smul _ hT.aemeasurable,
    smul_smul]
  congr 1
  change (c : ℝ≥0∞) = (c : ℝ≥0∞) * ((A univ).toNNReal : ℝ≥0∞) * (A univ)⁻¹
  rw [ENNReal.coe_toNNReal hArea, mul_assoc, ENNReal.mul_inv_cancel hA₀ hArea, mul_one]

end WP.V5.Brownian
