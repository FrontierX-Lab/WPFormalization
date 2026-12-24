import Papers.WP.Proof.Spectral.ActualCuspWeyl.LogProfileNorm
import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming

/-! Compactly supported logarithmic profiles in the same width-one quotient cusp. -/

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification WP.Analysis

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original projection of the actual half-open unit period. -/
def unitCuspPeriodProjection (P : SL(2, ℝ)) (z : horoballStrip 1 1) : OrbitSurface Γ :=
  OrbitSurface.projection Γ (P • (z : ℍ))

private theorem unitCuspPeriodProjection_injective
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1) :
    Injective (unitCuspPeriodProjection Γ P) := by
  intro z w hzw
  apply Subtype.ext
  apply (isometry_smul ℍ P).injective
  exact actual_unit_cusp_period_injective Γ P γ hγ hFrame
    ⟨z, z.2, rfl⟩ ⟨w, w.2, rfl⟩ hzw

/-- Extend a logarithmic profile by zero off its actual unit cusp. -/
def actualUnitCuspLogProfile (P : SL(2, ℝ)) (f : ℝ → ℂ) : OrbitSurface Γ → ℂ :=
  Function.extend (unitCuspPeriodProjection Γ P)
    (fun z => logHeightProfile (1 / 2) f (z : ℍ).im) 0

theorem actualUnitCuspLogProfile_on_period
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (f : ℝ → ℂ) (z : horoballStrip 1 1) :
    actualUnitCuspLogProfile Γ P f (unitCuspPeriodProjection Γ P z) =
      logHeightProfile (1 / 2) f (z : ℍ).im :=
  (unitCuspPeriodProjection_injective Γ P γ hγ hFrame).extend_apply _ _ z

/-- Translating a framed upper point to its unique half-open period leaves
physical and logarithmic height exactly the same. -/
theorem actualUnitCuspLogProfile_on_horoball
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (f : ℝ → ℂ) (z : ℍ) (hz : 1 < z.im) :
    actualUnitCuspLogProfile Γ P f (OrbitSurface.projection Γ (P • z)) =
      logHeightProfile (1 / 2) f z.im := by
  obtain ⟨n, hn⟩ := exists_integer_horizontal_reduce 1 z.re one_ne_zero
  let z' : ℍ := (n : ℝ) +ᵥ z
  have hz' : z' ∈ horoballStrip 1 1 := by
    refine ⟨?_, ?_⟩
    · change ((n : ℝ) +ᵥ z).re ∈ Ico (0 : ℝ) 1
      simpa only [UpperHalfPlane.vadd_re, add_comm, mul_one, abs_one] using hn
    · simpa only [z', UpperHalfPlane.vadd_im] using hz
  have hPoint : unitCuspPeriodProjection Γ P ⟨z', hz'⟩ =
      OrbitSurface.projection Γ (P • z) := by
    change OrbitSurface.projection Γ (P • z') = _
    have h := framed_parabolic_zpow P γ 1 hFrame n z
    rw [mul_one] at h
    rw [← show (γ : SL(2, ℝ)) ^ n • (P • z) = P • z' from h]
    change OrbitSurface.projection Γ ((γ ^ n : Γ) • (P • z)) = _
    exact OrbitSurface.projection_smul Γ (γ ^ n) (P • z)
  rw [← hPoint, actualUnitCuspLogProfile_on_period Γ P γ hγ hFrame]
  simp only [z', UpperHalfPlane.vadd_im]

/-- The actual original cusp profile is measurable on the original surface. -/
theorem measurable_actualUnitCuspLogProfile
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (f : ℝ → ℂ) (hf : Measurable f) :
    Measurable (actualUnitCuspLogProfile Γ P f) := by
  let E (z : ℍ) := OrbitSurface.projection Γ (P • z)
  have hE : Continuous E :=
    (OrbitSurface.continuous_projection Γ).comp (continuous_const_smul P)
  have hInj : InjOn E (horoballStrip 1 1) := by
    intro z hz w hw he
    exact congrArg Subtype.val
      (unitCuspPeriodProjection_injective Γ P γ hγ hFrame (show
        unitCuspPeriodProjection Γ P ⟨z, hz⟩ = unitCuspPeriodProjection Γ P ⟨w, hw⟩ from he))
  have hEmb : MeasurableEmbedding (unitCuspPeriodProjection Γ P) :=
    hE.continuousOn.measurableEmbedding (measurableSet_horoballStrip 1 1) hInj
  apply hEmb.measurable_extend _ measurable_const
  have hY : Measurable (fun z : horoballStrip 1 1 => (z : ℍ).im) :=
    UpperHalfPlane.continuous_im.measurable.comp measurable_subtype_coe
  unfold logHeightProfile
  exact ((measurable_const.mul (Real.measurable_log.comp hY)).exp).smul
    (hf.comp (Real.measurable_log.comp hY))

/-- The actual support lies in a compact set inside the genuine open cusp
whenever the profile has compact support in positive logarithmic height. -/
theorem actualUnitCuspLogProfile_tsupport_subset
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (f : ℝ → ℂ) (hf : HasCompactSupport f) :
    let E : ℝ × ℝ → OrbitSurface Γ :=
      fun a => OrbitSurface.projection Γ (P • horizontalCoordinates.symm a)
    tsupport (actualUnitCuspLogProfile Γ P f) ⊆ E '' (Icc 0 1 ×ˢ tsupport f) := by
  intro E
  have hE : Continuous E :=
    (OrbitSurface.continuous_projection Γ).comp
      ((continuous_const_smul P).comp horizontalCoordinates.symm.continuous)
  have hK : IsCompact (E '' (Icc 0 1 ×ˢ tsupport f)) :=
    (isCompact_Icc.prod hf).image hE
  apply closure_minimal _ hK.isClosed
  intro q hq
  have hq' : actualUnitCuspLogProfile Γ P f q ≠ 0 := hq
  have hRange : q ∈ range (unitCuspPeriodProjection Γ P) := by
    by_contra h
    exact hq' (Function.extend_apply' _ _ q h)
  obtain ⟨z, rfl⟩ := hRange
  have hz : logHeightProfile (1 / 2) f (z : ℍ).im ≠ 0 := by
    rwa [actualUnitCuspLogProfile_on_period Γ P γ hγ hFrame] at hq'
  have hz₁ : (z : ℍ).re ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self z.2.1
  have hz₂ : Real.log (z : ℍ).im ∈ tsupport f := subset_closure (by
    intro h
    exact hz (show Real.exp ((1 / 2 : ℝ) * Real.log (z : ℍ).im) •
      f (Real.log (z : ℍ).im) = 0 by rw [h, smul_zero]))
  refine ⟨horizontalCoordinates z, ⟨hz₁, hz₂⟩, ?_⟩
  change OrbitSurface.projection Γ (P • horizontalCoordinates.symm (horizontalCoordinates z)) =
    OrbitSurface.projection Γ (P • (z : ℍ))
  rw [horizontalCoordinates.symm_apply_apply]

/-- Actual compact support on the original quotient, via the compact
projected logarithmic cylinder. -/
theorem hasCompactSupport_actualUnitCuspLogProfile
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (f : ℝ → ℂ) (hf : HasCompactSupport f) :
    HasCompactSupport (actualUnitCuspLogProfile Γ P f) := by
  let E : ℝ × ℝ → OrbitSurface Γ :=
    fun a => OrbitSurface.projection Γ (P • horizontalCoordinates.symm a)
  have hE : Continuous E :=
    (OrbitSurface.continuous_projection Γ).comp
      ((continuous_const_smul P).comp horizontalCoordinates.symm.continuous)
  exact ((isCompact_Icc.prod hf).image hE).of_isClosed_subset isClosed_closure
    (actualUnitCuspLogProfile_tsupport_subset Γ P γ hγ hFrame f hf)

end WP.Geometry.HyperbolicCusps
