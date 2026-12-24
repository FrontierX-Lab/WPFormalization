import Papers.WP.Proof.Geometry.ActualWeakGradient.WeakGradientUnique

/-! The fixed actual weak energy equals the energy of any genuine weak
gradient, by uniqueness and the actual hyperbolic area. The infimum does not
manufacture a zero energy or conceal a desired equality hypothesis. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

theorem upperHalfPlane_ae_of_plane_ae {P : Plane → Prop} (h : ∀ᵐ p ∂volume, P p) :
    ∀ᵐ z : ℍ ∂volume, P (z.re, z.im) := by
  have hc : ∀ᵐ z : ℂ ∂volume, P (z.re, z.im) :=
    Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h
  have hq : Measure.QuasiMeasurePreserving UpperHalfPlane.coe
      (volume.comap UpperHalfPlane.coe) (volume : Measure ℂ) := by
    refine ⟨UpperHalfPlane.measurable_coe, ?_⟩
    rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hd : (volume : Measure ℍ) ≪ (volume : Measure ℂ).comap UpperHalfPlane.coe := by
    rw [UpperHalfPlane.volume_def]
    exact withDensity_absolutelyContinuous _ _
  exact hd.ae_le (hq.ae hc)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem actual_weak_gradient_unique_upstairs {u : ActualPDE.Surface Γ → ℂ}
    {gx gy gx' gy' : Plane → ℂ} (h : IsWeakGradient Γ u gx gy)
    (h' : IsWeakGradient Γ u gx' gy') :
    ∀ᵐ z : ℍ ∂volume, gx (z.re, z.im) = gx' (z.re, z.im) ∧
      gy (z.re, z.im) = gy' (z.re, z.im) := by
  have hopen : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  obtain ⟨hx, hy⟩ := weakGradientOn_unique hopen h h'
  have hx' := (ae_restrict_iff' hopen.measurableSet).mp hx
  have hy' := (ae_restrict_iff' hopen.measurableSet).mp hy
  have hup := upperHalfPlane_ae_of_plane_ae (hx'.and hy')
  filter_upwards [hup] with z hz
  exact ⟨hz.1 z.im_pos, hz.2 z.im_pos⟩

theorem gradientEnergy_eq_of_weak_gradients {u : ActualPDE.Surface Γ → ℂ}
    {gx gy gx' gy' : Plane → ℂ} (h : IsWeakGradient Γ u gx gy)
    (h' : IsWeakGradient Γ u gx' gy') :
    gradientEnergy Γ gx gy = gradientEnergy Γ gx' gy' := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (actual_weak_gradient_unique_upstairs Γ h h')] with z hz
  rw [hz.1, hz.2]

/-- The actual infimum is identified by a proved uniqueness theorem. -/
theorem weakEnergy_eq_gradientEnergy {u : ActualPDE.Surface Γ → ℂ}
    {gx gy : Plane → ℂ} (h : IsWeakGradient Γ u gx gy) :
    weakEnergy Γ u = gradientEnergy Γ gx gy := by
  apply le_antisymm
  · exact iInf_le_of_le gx (iInf_le_of_le gy (iInf_le_of_le h le_rfl))
  · refine le_iInf fun gx' => le_iInf fun gy' => le_iInf fun h' => ?_
    exact le_of_eq (gradientEnergy_eq_of_weak_gradients Γ h h')

end WP.V5.Stage1.FermiCollar
