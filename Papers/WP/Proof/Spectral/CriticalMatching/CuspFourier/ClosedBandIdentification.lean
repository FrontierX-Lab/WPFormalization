import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.ProjectedPeriodBand
import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.PeriodBandImage

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CuspFourier
open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Stage1.MovingObservation
open scoped UpperHalfPlane MatrixGroups

/-- Exact conversion of the existing logheight rectangle to PHYSICAL height.
Both physical endpoints are positive; no log default outside its domain is used. -/
theorem framedCompactBand_physical (P : SL(2,ℝ)) (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    framedCompactBand P (Real.log a) (Real.log b)=
      (fun z : ℍ => P • z) '' {z : ℍ | z.re∈Icc 0 1 ∧ z.im∈Icc a b} := by
  unfold framedCompactBand
  rw [←image_image]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,hxy,rfl⟩
    refine ⟨hxy.1,?_,?_⟩
    · change a ≤ Real.exp y
      simpa only [Real.exp_log ha] using! Real.exp_le_exp.mpr hxy.2.1
    · change Real.exp y ≤ b
      simpa only [Real.exp_log hb] using! Real.exp_le_exp.mpr hxy.2.2
  · intro hz
    refine ⟨horizontalCoordinates z,⟨hz.1,?_,?_⟩,horizontalCoordinates.symm_apply_apply z⟩
    · exact Real.log_le_log ha hz.2.1
    · exact Real.log_le_log z.im_pos hz.2.2

/-- The WHOLE existing actual closed cylinder band equals the projected
half-open physical rectangle. Its seam is identified by the SAME original
period-one deck element, not discarded pointwise or assumed negligible. -/
theorem actualCuspBand_eq_physicalCuspAnnulus (Γ : Subgroup SL(2,ℝ)) (γ : Γ)
    (P : SL(2,ℝ)) (hf : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    actualCuspBand Γ γ P 1 hf (Real.log a) (Real.log b)=physicalCuspAnnulus Γ P a b := by
  rw [actualCuspBand_eq_projected_period,framedCompactBand_physical P a b ha hb]
  apply Subset.antisymm
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    by_cases hx : z.re<1
    · exact ⟨P • z,⟨z,⟨⟨hz.1.1,hx⟩,hz.2⟩,rfl⟩,rfl⟩
    · have hxeq : z.re=1 := le_antisymm hz.1.2 (le_of_not_gt hx)
      let w : ℍ := (-1:ℝ) +ᵥ z
      have hw : w∈physicalPeriodBand a b := by
        change w.re∈Ico (0:ℝ) 1 ∧ w.im∈Icc a b
        dsimp only [w]
        rw [UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im,hxeq]
        exact ⟨by norm_num,hz.2⟩
      refine ⟨P • w,⟨w,hw,rfl⟩,?_⟩
      have hact : (γ⁻¹:Γ) • (P • z)=P • w := by
        change (γ:SL(2,ℝ))⁻¹ • (P • z)=P • w
        simpa only [zpow_neg_one,Int.cast_neg,Int.cast_one,mul_one] using framed_parabolic_zpow P γ 1 hf (-1) z
      rw [←hact]
      exact OrbitSurface.projection_smul Γ γ⁻¹ (P • z)
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨P • z,⟨z,⟨Ico_subset_Icc_self hz.1,hz.2⟩,rfl⟩,rfl⟩

end WP.V5.Stage1.CuspFourier
