import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.BaseIdentity
import Papers.WP.Proof.Geometry.ActualCuspAnnuli

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.MovingObservation
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Stage1.MarkedQuotientTransport
open scoped UpperHalfPlane MatrixGroups

/-- The genuine cylinder inclusion commutes with the original upper-half-plane
projection, for both allowed SL signs of the parabolic generator. -/
theorem actualCylinderInclusion_coordinate (Γ : Subgroup SL(2,ℝ)) (γ : Γ)
    (P : SL(2,ℝ)) (q : ℝ)
    (hform : inFrame P γ=unipotent q ∨ inFrame P γ=-unipotent q) (z : ℍ) :
    actualCylinderInclusion Γ γ P q hform (parabolicCylinderMap P q z)=OrbitSurface.projection Γ z := by
  change cuspInclusion Γ γ ((parabolicQuotientHomeomorph P γ q hform).symm
    ((parabolicQuotientHomeomorph P γ q hform) (OrbitSurface.projection _ z))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- A period-one coordinate point is the original actual projected point in
that SL frame. This does not assert a Euclidean/isometric cylinder metric. -/
theorem actualCylinderInclusion_framed (Γ : Subgroup SL(2,ℝ)) (γ : Γ)
    (P : SL(2,ℝ))
    (hform : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1) (x h : ℝ) :
    actualCylinderInclusion Γ γ P 1 hform ((x : AddCircle (1:ℝ)),h)=
      OrbitSurface.projection Γ (P • horizontalCoordinates.symm (x,h)) := by
  convert actualCylinderInclusion_coordinate Γ γ P 1 hform
    (P • horizontalCoordinates.symm (x,h)) using 1
  congr 1
  simp only [parabolicCylinderMap,cuspCoordinates,Homeomorph.trans_apply,
    Homeomorph.smul_apply,inv_smul_smul,Homeomorph.apply_symm_apply]

/-- The actual compact cusp cylinder band is EXACTLY the projection of one
closed period rectangle. Its seam is retained; no injectivity or null-boundary
assumption is needed for this set identity. -/
theorem actualCuspBand_eq_projected_period (Γ : Subgroup SL(2,ℝ)) (γ : Γ)
    (P : SL(2,ℝ))
    (hform : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1) (a b : ℝ) :
    actualCuspBand Γ γ P 1 hform a b=OrbitSurface.projection Γ '' framedCompactBand P a b := by
  let _ : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨x,hx,hxp⟩ := AddCircle.eq_coe_Ico p.1
    refine ⟨P • horizontalCoordinates.symm (x,p.2),⟨(x,p.2),⟨Ico_subset_Icc_self hx,hp.2⟩,rfl⟩,?_⟩
    rw [←actualCylinderInclusion_framed Γ γ P hform x p.2,hxp]
  · rintro _ ⟨_,⟨⟨x,h⟩,hx,rfl⟩,rfl⟩
    exact ⟨((x : AddCircle (1:ℝ)),h),⟨mem_univ _,hx.2⟩,
      actualCylinderInclusion_framed Γ γ P hform x h⟩

/-- The actual quotient marking maps the WHOLE period-one cusp annulus to
the actual target annulus when it has the prescribed framed coordinates.
Neither a measure identity nor a desired observation is assumed. -/
theorem marked_period_band_image (Γ₀ Γ₁ : Subgroup SL(2,ℝ)) (γ₀ : Γ₀) (γ₁ : Γ₁)
    (P₀ P₁ : SL(2,ℝ))
    (hform₀ : inFrame P₀ γ₀=unipotent 1 ∨ inFrame P₀ γ₀=-unipotent 1)
    (hform₁ : inFrame P₁ γ₁=unipotent 1 ∨ inFrame P₁ γ₁=-unipotent 1)
    (a b : ℝ) (U : Set ℍ) (φ : ℍ → ℍ) (hKU : framedCompactBand P₀ a b ⊆ U)
    (hband : ∀ x∈Icc (0:ℝ) 1,∀ h∈Icc a b,
      φ (P₀ • horizontalCoordinates.symm (x,h))=P₁ • horizontalCoordinates.symm (x,h))
    (e : (OrbitSurface.projection Γ₀ '' U) ≃ₜ (OrbitSurface.projection Γ₁ '' (φ '' U)))
    (he : ∀ z : U,(e (imageProjection (OrbitSurface.projection Γ₀) U z)).val=
      OrbitSurface.projection Γ₁ (φ z.val)) :
    (Subtype.val : (OrbitSurface.projection Γ₁ '' (φ '' U)) → OrbitSurface Γ₁) ''
      (e '' ((Subtype.val : (OrbitSurface.projection Γ₀ '' U) → OrbitSurface Γ₀) ⁻¹'
        actualCuspBand Γ₀ γ₀ P₀ 1 hform₀ a b))=
      actualCuspBand Γ₁ γ₁ P₁ 1 hform₁ a b := by
  rw [actualCuspBand_eq_projected_period Γ₀ γ₀ P₀ hform₀,
    actualCuspBand_eq_projected_period Γ₁ γ₁ P₁ hform₁]
  apply Subset.antisymm
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    obtain ⟨_,⟨⟨x,h⟩,hxh,rfl⟩,hyz⟩ := hy
    have hzU := hKU ⟨(x,h),hxh,rfl⟩
    have hey : imageProjection (OrbitSurface.projection Γ₀) U
        ⟨P₀ • horizontalCoordinates.symm (x,h),hzU⟩=y := Subtype.ext hyz
    rw [←hey,he,hband x hxh.1 h hxh.2]
    exact ⟨P₁ • horizontalCoordinates.symm (x,h),⟨(x,h),hxh,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨⟨x,h⟩,hxh,rfl⟩,rfl⟩
    have hzU := hKU ⟨(x,h),hxh,rfl⟩
    let y := imageProjection (OrbitSurface.projection Γ₀) U
      ⟨P₀ • horizontalCoordinates.symm (x,h),hzU⟩
    refine ⟨e y,⟨y,?_,rfl⟩,?_⟩
    · exact ⟨P₀ • horizontalCoordinates.symm (x,h),⟨(x,h),hxh,rfl⟩,rfl⟩
    · rw [he,hband x hxh.1 h hxh.2]

end WP.V5.Stage1.MovingObservation
