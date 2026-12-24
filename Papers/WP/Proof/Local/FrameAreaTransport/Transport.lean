import Papers.WP.Proof.Local.FrameAreaTransport.Upright
import Papers.WP.Proof.Local.FrameCosetBorel.IntegralBorel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.FrameArea
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

/-- Joint Borel pullback of an actual root-coordinate test to frames. -/
theorem measurable_root_frame_test (F : SurfaceGroup × ℍ → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun p : SurfaceGroup × PSL2 => F (p.1,p.2 • UpperHalfPlane.I)) :=
  hF.comp (measurable_fst.prodMk (continuous_snd.smul continuous_const).measurable)

/-- Angle removal on the swapped side keeps the genuine conjugated group and
inverse-frame point. No angle-zero sampling law is substituted. -/
theorem frame_swap_lintegral (F : SurfaceGroup × ℍ → ℝ≥0∞) (hF : Measurable F)
    (hK : ∀ (Γ : SurfaceGroup) (k : PSL2), k • UpperHalfPlane.I=UpperHalfPlane.I →
      ∀ z : ℍ, F (reframedSurface Γ k,k⁻¹ • z)=F (Γ,z)) (Γ : SurfaceGroup) :
    (∫⁻ g in frameFundamentalSet Γ,
      F (reframedSurface Γ g,g⁻¹ • UpperHalfPlane.I) ∂modelFrameHaar)=
      ∫⁻ z in dirichletDomain Γ,
        F (reframedSurface Γ (uprightFrame z),(uprightFrame z)⁻¹ • UpperHalfPlane.I) ∂volume := by
  let := rotationAngleLaw_isProbability
  have hs : Measurable (fun g : PSL2 => reframedSurface Γ g) :=
    SurfaceRooting.measurable_reframedSurface.comp (measurable_const.prodMk measurable_id)
  have hi : Measurable (fun g : PSL2 => g⁻¹ • UpperHalfPlane.I) :=
    ((continuous_inv : Continuous (fun g : PSL2 => g⁻¹)).smul continuous_const).measurable
  rw [frame_dirichlet_lintegral Γ
    (fun g : PSL2 => F (reframedSurface Γ g,g⁻¹ • UpperHalfPlane.I))
    (hF.comp (hs.prodMk hi))]
  apply lintegral_congr
  intro z
  simp only [rotated_swap_eq_upright F hK Γ z,lintegral_const,measure_univ,mul_one]

/-- The original unnormalized physical-area expectation has a genuinely Borel
outer integrand, for arbitrary covolume and nonnegative extended tests. -/
theorem measurable_area_left_integral (F : SurfaceGroup × ℍ → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun Γ => ∫⁻ z in dirichletDomain Γ, F (Γ,z) ∂volume) := by
  have hm := FrameCoset.measurable_frame_left_integral _ (measurable_root_frame_test F hF)
  convert hm using 1
  funext Γ
  exact (frame_root_lintegral Γ (fun z => F (Γ,z))
    (hF.comp (measurable_const.prodMk measurable_id))).symm

/-- The swapped area-coordinate expectation is Borel after actual root-frame
invariance, using the original full subgroup and physical area. -/
theorem measurable_area_right_integral (F : SurfaceGroup × ℍ → ℝ≥0∞) (hF : Measurable F)
    (hK : ∀ (Γ : SurfaceGroup) (k : PSL2), k • UpperHalfPlane.I=UpperHalfPlane.I →
      ∀ z : ℍ, F (reframedSurface Γ k,k⁻¹ • z)=F (Γ,z)) :
    Measurable (fun Γ => ∫⁻ z in dirichletDomain Γ,
      F (reframedSurface Γ (uprightFrame z),(uprightFrame z)⁻¹ • UpperHalfPlane.I) ∂volume) := by
  have hm := FrameCoset.measurable_frame_right_integral _ (measurable_root_frame_test F hF)
  convert hm using 1
  funext Γ
  exact (frame_swap_lintegral F hF hK Γ).symm

/-- Genuine coordinate reduction ONLY: the unapproved frame-transport target
is an explicit premise. No inhabitant of that target, new ordinary input or
unframed manifold mass-transport theorem is supplied here. -/
theorem area_transport_of_frame_target
    (hTransport : FrameCoset.ActualIRSFrameTransportTarget)
    (η : Measure SurfaceGroup) (hη : IsProbabilityMeasure η)
    (hInv : ∀ h : PSL2, η.map (fun Γ => reframedSurface Γ h)=η)
    (F : SurfaceGroup × ℍ → ℝ≥0∞) (hF : Measurable F)
    (hDeck : ∀ (Γ : SurfaceGroup) (a : Deck Γ) (z : ℍ), F (Γ,(a : PSL2) • z)=F (Γ,z))
    (hK : ∀ (Γ : SurfaceGroup) (k : PSL2), k • UpperHalfPlane.I=UpperHalfPlane.I →
      ∀ z : ℍ, F (reframedSurface Γ k,k⁻¹ • z)=F (Γ,z)) :
    (∫⁻ Γ, ∫⁻ z in dirichletDomain Γ, F (Γ,z) ∂volume ∂η)=
      ∫⁻ Γ, ∫⁻ z in dirichletDomain Γ,
        F (reframedSurface Γ (uprightFrame z),(uprightFrame z)⁻¹ • UpperHalfPlane.I) ∂volume ∂η := by
  have he := hTransport η hη hInv
    (fun p : SurfaceGroup × PSL2 => F (p.1,p.2 • UpperHalfPlane.I))
    (measurable_root_frame_test F hF) (by
      intro Γ a g
      change F (Γ,((a : PSL2)*g) • UpperHalfPlane.I)=F (Γ,g • UpperHalfPlane.I)
      rw [mul_smul]
      exact hDeck Γ a _)
  calc
    _ = ∫⁻ Γ, ∫⁻ g in frameFundamentalSet Γ,
        F (Γ,g • UpperHalfPlane.I) ∂modelFrameHaar ∂η := by
      apply lintegral_congr
      intro Γ
      exact (frame_root_lintegral Γ (fun z => F (Γ,z))
        (hF.comp (measurable_const.prodMk measurable_id))).symm
    _ = ∫⁻ Γ, ∫⁻ g in frameFundamentalSet Γ,
        F (reframedSurface Γ g,g⁻¹ • UpperHalfPlane.I) ∂modelFrameHaar ∂η := he
    _ = _ := lintegral_congr (fun Γ => frame_swap_lintegral F hF hK Γ)

end WP.V5.Local.FrameArea
