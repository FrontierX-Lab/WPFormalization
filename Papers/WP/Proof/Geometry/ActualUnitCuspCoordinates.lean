import Papers.WP.Proof.Geometry.ParabolicCylinderCoordinates
import Papers.WP.Proof.Geometry.UnitCuspGeometry
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The logarithmic coordinates \((s,t)\) on the actual length-one cylinder.
In these coordinates its old hyperbolic area is exactly \(e^{-t}\,ds\,dt\). -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Pointwise
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicCusps

/-- In actual logarithmic upper-half-plane coordinates, Poincaré volume is
Lebesgue measure in the horizontal direction times exp(-t) dt. -/
theorem map_log_cusp_coordinates_volume :
    Measure.map horizontalCoordinates (volume : Measure ℍ) =
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
        (fun p => ENNReal.ofReal (Real.exp (-p.2))) := by
  let ν := (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (Real.exp (-t)))
  have hν : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t))) := by fun_prop
  rw [← prod_withDensity_right hν]
  change Measure.map horizontalCoordinates (volume : Measure ℍ) = (volume : Measure ℝ).prod ν
  symm
  apply Measure.prod_eq
  intro U V hU hV
  rw [Measure.map_apply horizontalCoordinates.continuous.measurable (hU.prod hV)]
  have hPre : UpperHalfPlane.coe '' (horizontalCoordinates ⁻¹' (U ×ˢ V)) =
      Complex.measurableEquivRealProd.symm '' (U ×ˢ (Real.exp '' V)) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w.re, w.im), ⟨hw.1, Real.log w.im, hw.2, Real.exp_log w.im_pos⟩, rfl⟩
    · rintro ⟨⟨x, _⟩, ⟨hx, t, ht, rfl⟩, rfl⟩
      refine ⟨⟨⟨x, Real.exp t⟩, Real.exp_pos t⟩, ⟨hx, ?_⟩, rfl⟩
      change Real.log (Real.exp t) ∈ V
      rwa [Real.log_exp]
  rw [UpperHalfPlane.volume_eq_lintegral, hPre,
    ← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  simp_rw [WP.Geometry.HyperbolicArea.density_eq_ofReal]
  change (∫⁻ p : ℝ × ℝ in U ×ˢ (Real.exp '' V),
    ENNReal.ofReal (1 / p.2 ^ 2) ∂volume.prod volume) = volume U * ν V
  rw [setLIntegral_prod _ (by fun_prop)]
  change (∫⁻ _ : ℝ in U, ∫⁻ y in Real.exp '' V, ENNReal.ofReal (1 / y ^ 2)) =
    volume U * ν V
  rw [lintegral_const, Measure.restrict_apply_univ, mul_comm,
    show ν V = _ from withDensity_apply _ hV]
  congr 1
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hV
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) (Real.exp_monotone.monotoneOn V)]
  apply lintegral_congr
  intro t
  rw [← ENNReal.ofReal_mul (Real.exp_pos t).le, Real.exp_neg]
  congr 1
  have h := Real.exp_ne_zero t
  field_simp

/-- The real logarithmic coordinate formula descends to the same original
surface area via the exact half-open period of the genuine width-one chart. -/
theorem actual_unit_cusp_log_coordinate_area
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1) :
    Measure.map (fun p : ℝ × ℝ => OrbitSurface.projection Γ (P • horizontalCoordinates.symm p))
      ((((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
        (fun p => ENNReal.ofReal (Real.exp (-p.2)))).restrict (Ico 0 1 ×ˢ Ioi 0)) =
      (OrbitSurface.area Γ).restrict
        (OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 1)) := by
  let B := Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)
  let S := horoballStrip 1 1
  have hS : horizontalCoordinates ⁻¹' B = S := by
    ext z
    change z.re ∈ Ico (0 : ℝ) 1 ∧ 0 < Real.log z.im ↔ z.re ∈ Ico (0 : ℝ) 1 ∧ 1 < z.im
    rw [Real.log_pos_iff z.im_pos.le]
  rw [← map_log_cusp_coordinates_volume]
  change Measure.map _ ((Measure.map horizontalCoordinates (volume : Measure ℍ)).restrict B) = _
  rw [horizontalCoordinates.measurableEmbedding.restrict_map volume B, hS,
    Measure.map_map (by fun_prop) horizontalCoordinates.continuous.measurable]
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul P
  have hFrame : MeasurePreserving e volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P) volume
  have hFrame' : MeasurePreserving e (volume.restrict S) (volume.restrict (e '' S)) := by
    have he := e.measurableEmbedding.restrict_map volume (e '' S)
    rw [hFrame.map_eq, Set.preimage_image_eq _ e.injective] at he
    exact ⟨e.continuous.measurable, he.symm⟩
  have hQ := OrbitSurface.measurePreserving_projection_area_restrict Γ
    (e.measurableEmbedding.measurableSet_image.mpr (measurableSet_horoballStrip 1 1))
    (actual_unit_cusp_period_injective Γ P γ hγ hForm)
  simpa [e, Function.comp_def] using (hQ.comp hFrame').map_eq

/-- The actual area beyond logarithmic depth u in one original unit
cusp is exactly exp(-u), without an assumption on the total surface area. -/
theorem actual_unit_cusp_log_coordinate_tail_area
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (u : ℝ) (hu : 0 ≤ u) :
    OrbitSurface.area Γ
      (OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 (Real.exp u))) =
      ENNReal.ofReal (Real.exp (-u)) := by
  let E : ℍ ≃ₜ ℍ := Homeomorph.smul P
  have hExp : 1 ≤ Real.exp u := by
    simpa only [Real.exp_zero] using Real.exp_monotone hu
  have hSub : horoballStrip 1 (Real.exp u) ⊆ horoballStrip 1 1 :=
    fun z hz => ⟨hz.1, hExp.trans_lt hz.2⟩
  have hMeas : MeasurableSet ((fun z : ℍ => P • z) '' horoballStrip 1 (Real.exp u)) :=
    E.measurableEmbedding.measurableSet_image.mpr (measurableSet_horoballStrip 1 (Real.exp u))
  rw [OrbitSurface.area_image Γ hMeas
    ((actual_unit_cusp_period_injective Γ P γ hγ hForm).mono (image_mono hSub))]
  change volume ((Matrix.SpecialLinearGroup.mapGL ℝ P) • horoballStrip 1 (Real.exp u)) = _
  rw [measure_smul, volume_horoballStrip _ _ (Real.exp_pos u), Real.exp_neg, one_div]

end WP.Geometry.HyperbolicCusps
