import Papers.WP.Proof.Spectral.Funnel.Energy.ModeHalfLineMass

/-! At a fixed Fermi radius the actual quotient measure is zero, including
the original seam at each end of the chosen period. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory Filter
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Removing the slice at the starting radius does not change the genuine
physical measure of the radial tail. -/
theorem actual_fermi_closed_tail_ae_eq
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (R : ℝ) :
    let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
    (OrbitSurface.projection Γ '' (e '' (Ici R ×ˢ Ico (0 : ℝ) 1))) =ᵐ[OrbitSurface.area Γ]
      (OrbitSurface.projection Γ '' (e '' (Ioi R ×ˢ Ico (0 : ℝ) 1))) := by
  dsimp only
  let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
  let π := OrbitSurface.projection Γ
  let B := ({R} : Set ℝ) ×ˢ Icc (0 : ℝ) 1
  have hComp : IsCompact (π '' (e '' B)) :=
    ((isCompact_singleton.prod isCompact_Icc).image e.continuous).image
      (OrbitSurface.continuous_projection Γ)
  have hB : MeasurableSet B := (measurableSet_singleton R).prod measurableSet_Icc
  have hV : volume B = 0 := by
    change (volume.prod volume) B = 0
    rw [Measure.prod_prod]
    simp
  have hV' : volume (e '' B) = 0 := by
    have h := (axialFermiChart_symm_measurePreserving (γ : SL(2, ℝ)) hγ).measure_preimage
      (e.measurableEmbedding.measurableSet_image.mpr hB).nullMeasurableSet
    rw [Set.preimage_image_eq _ e.injective] at h
    rw [← h, physicalFermiArea, withDensity_apply _ hB]
    rw [Measure.restrict_eq_zero.mpr hV, lintegral_zero_measure]
  have hNull : OrbitSurface.area Γ (π '' (e '' B)) = 0 := by
    have hSat : volume (π ⁻¹' (π '' (e '' B))) = 0 := by
      rw [OrbitSurface.preimage_image_projection]
      apply measure_iUnion_null
      intro a
      rw [measure_smul]
      exact hV'
    rw [OrbitSurface.area_apply Γ hComp.measurableSet]
    exact measure_mono_null inter_subset_left hSat
  have hAlmost : ∀ᵐ z ∂OrbitSurface.area Γ, z ∉ π '' (e '' B) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hNull
  filter_upwards [hAlmost] with z hz
  apply propext
  constructor
  · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨e p, ⟨p, ⟨?_, hp.2⟩, rfl⟩, rfl⟩
    change R < p.1
    apply lt_of_le_of_ne (show R ≤ p.1 from hp.1)
    intro he
    exact hz ⟨e p, ⟨p, ⟨he.symm, hp.2.1, hp.2.2.le⟩, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨e p, ⟨p, ⟨(show R < p.1 from hp.1).le, hp.2⟩, rfl⟩, rfl⟩

end WP.V5.Spectral.FunnelModes
