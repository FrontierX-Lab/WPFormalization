import Papers.WP.Proof.Local.QuotientMassTransport.Conjugacy
import Papers.WP.Proof.Local.FrameAreaTransport.Transport

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.QuotientMassTransport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Statements

/-- A root-fixing actual conjugacy transports both marked points. -/
theorem pair_test_root_fixing (C : QuotientClassicalGeometry)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (hm : IsometryInvariantPairTest C m) (Γ : SurfaceGroup) (k : PSL2)
    (hk : k • UpperHalfPlane.I=UpperHalfPlane.I) (z : ℍ) :
    m (reframedSurface Γ k) (root (reframedSurface Γ k))
      (projection (reframedSurface Γ k) (k⁻¹ • z))=m Γ (root Γ) (projection Γ z) := by
  have he : reframePointEquiv Γ k (root Γ)=root (reframedSurface Γ k) := by
    change projection (reframedSurface Γ k) (k⁻¹ • UpperHalfPlane.I)=
      projection (reframedSurface Γ k) UpperHalfPlane.I
    apply congrArg (projection (reframedSurface Γ k))
    exact inv_smul_eq_iff.mpr hk.symm
  simpa only [he,reframePointEquiv_projection] using
    pair_test_reframe C m hm Γ k (root Γ) (projection Γ z)

/-- The actual positive section takes the SECOND original point to the new
root and the FIRST original root to the inverse-section point. -/
theorem pair_test_swap_upright (C : QuotientClassicalGeometry)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (hm : IsometryInvariantPairTest C m) (Γ : SurfaceGroup) (z : ℍ) :
    m (reframedSurface Γ (FrameArea.uprightFrame z))
      (root (reframedSurface Γ (FrameArea.uprightFrame z)))
      (projection (reframedSurface Γ (FrameArea.uprightFrame z))
        ((FrameArea.uprightFrame z)⁻¹ • UpperHalfPlane.I))=
      m Γ (projection Γ z) (root Γ) := by
  have he : reframePointEquiv Γ (FrameArea.uprightFrame z) (projection Γ z)=
      root (reframedSurface Γ (FrameArea.uprightFrame z)) := by
    rw [reframePointEquiv_projection]
    change projection _ ((FrameArea.uprightFrame z)⁻¹ • z)=projection _ UpperHalfPlane.I
    have hz : (FrameArea.uprightFrame z)⁻¹ • z=UpperHalfPlane.I :=
      inv_smul_eq_iff.mpr (FrameArea.uprightFrame_smul_I z).symm
    rw [hz]
  have he0 : reframePointEquiv Γ (FrameArea.uprightFrame z) (root Γ)=
      projection (reframedSurface Γ (FrameArea.uprightFrame z))
        ((FrameArea.uprightFrame z)⁻¹ • UpperHalfPlane.I) := rfl
  simpa only [he,he0] using
    pair_test_reframe C m hm Γ (FrameArea.uprightFrame z) (projection Γ z) (root Γ)

/-- The REVERSED actual two-point test is jointly Borel as a theorem, from
actual root swapping and the original given forward pullback's Borelness. -/
theorem measurable_swapped_pair_pullback (C : QuotientClassicalGeometry)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (hm : IsometryInvariantPairTest C m)
    (hB : Measurable (fun p : SurfaceGroup × ℍ => m p.1 (root p.1) (projection p.1 p.2))) :
    Measurable (fun p : SurfaceGroup × ℍ => m p.1 (projection p.1 p.2) (root p.1)) := by
  have hP : Measurable (fun p : SurfaceGroup × ℍ =>
      (reframedSurface p.1 (FrameArea.uprightFrame p.2),
        (FrameArea.uprightFrame p.2)⁻¹ • UpperHalfPlane.I)) :=
    (SurfaceRooting.measurable_reframedSurface.comp
      (measurable_fst.prodMk (FrameArea.continuous_uprightFrame.measurable.comp measurable_snd))).prodMk
      (((FrameArea.continuous_uprightFrame.comp continuous_snd).inv.smul continuous_const).measurable)
  convert hB.comp hP using 1
  funext p
  exact (pair_test_swap_upright C m hm p.1 p.2).symm

end WP.V5.Local.QuotientMassTransport
