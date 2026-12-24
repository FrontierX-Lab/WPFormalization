import Papers.WP.Proof.Geometry.ActualRelativeCollar.AreaDensity

/-! A constant-radius circle has zero area in an embedded physical Fermi
chart of the quotient. The calculation uses the actual restricted area. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set WP.V5.Stage1.FermiCollar WP.V5.Spectral.RelativeCollar
open WP.V5.Spectral.CollarInflation
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Spectral.RelativeGeodesic

/-- Every constant-radius curve in an injective period-one Fermi chart has
zero area for the actual ambient quotient measure. -/
theorem actual_fermi_cuff_area_zero (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (A : SL(2, ℝ)) (ell r : ℝ) (hell : 0 < ell)
    (hinj : InjOn (actualFermiMap Γ A ell) ({r} ×ˢ Ico (0 : ℝ) 1)) :
    OrbitSurface.area Γ (actualFermiMap Γ A ell '' ({r} ×ˢ Ico (0 : ℝ) 1)) = 0 := by
  let S : Set (ℝ × ℝ) := {r} ×ˢ Ico 0 1
  have hs : MeasurableSet S := (measurableSet_singleton r).prod measurableSet_Ico
  have hVolume : volume S = 0 := by
    rw [Measure.volume_eq_prod]
    simp [S, Measure.prod_prod]
  have hSzero : physicalFermiArea ell S = 0 := by
    rw [physicalFermiArea, withDensity_apply _ hs, Measure.restrict_eq_zero.mpr hVolume,
      lintegral_zero_measure]
  have he := congrArg (fun ν : Measure (OrbitSurface Γ) => ν univ)
    (actual_fermi_piece_map_eq Γ A ell hell S hs hinj)
  simpa only [Measure.map_apply (actual_fermi_map_continuous Γ A ell).measurable
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, hSzero] using he.symm

/-- Identification of the seam makes the half-open chart image a closed
curve in the actual quotient. -/
theorem actual_fermi_cuff_isClosed (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (A : SL(2, ℝ)) (ell r : ℝ)
    (hPeriod : actualFermiMap Γ A ell (r, 0) = actualFermiMap Γ A ell (r, 1)) :
    IsClosed (actualFermiMap Γ A ell '' ({r} ×ˢ Ico (0 : ℝ) 1)) := by
  have hImage : actualFermiMap Γ A ell '' ({r} ×ˢ Icc (0 : ℝ) 1) =
      actualFermiMap Γ A ell '' ({r} ×ˢ Ico (0 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨s,t⟩, ⟨hs,ht⟩, rfl⟩
      change s = r at hs
      subst s
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · exact ⟨(r,t), ⟨mem_singleton _, ht.1, hlt⟩, rfl⟩
      · exact ⟨(r,0), ⟨mem_singleton _, le_rfl, zero_lt_one⟩, hPeriod⟩
    · exact image_mono (prod_mono Subset.rfl Ico_subset_Icc_self)
  rw [← hImage]
  exact ((isCompact_singleton.prod isCompact_Icc).image
    (actual_fermi_map_continuous Γ A ell)).isClosed

end WP.Spectral.RelativeGeodesic
