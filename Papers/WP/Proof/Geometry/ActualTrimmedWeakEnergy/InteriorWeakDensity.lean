import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualDomainWeakCovariance

/-! The density of an arbitrary genuine quotient weak gradient on the actual
interior is measurable and deck invariant a.e. No geodesic boundary or
boundary-null premise is needed: boundary values are not used. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel ConvexDomain

theorem actual_interior_weak_gradient_unique (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C : Set ℍ) (hI : (interior C).Nonempty)
    (u : Space Gamma C → ℂ) (gx gy gx' gy' : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Gamma C hI u) gx gy)
    (hw' : WeakGradientOn (planeInterior C) (domainPlaneLift Gamma C hI u) gx' gy') :
    ∀ᵐ z : ℍ ∂volume, z ∈ interior C →
      gx (z.re, z.im) = gx' (z.re, z.im) ∧ gy (z.re, z.im) = gy' (z.re, z.im) := by
  obtain ⟨hx, hy⟩ := weakGradientOn_unique (planeInterior_isOpen C) hw hw'
  have hx' := (ae_restrict_iff' (planeInterior_isOpen C).measurableSet).mp hx
  have hy' := (ae_restrict_iff' (planeInterior_isOpen C).measurableSet).mp hy
  filter_upwards [upperHalfPlane_ae_of_plane_ae (hx'.and hy')] with z hz
  intro hzI
  have hp : (z.re, z.im) ∈ planeInterior C := ⟨z.im_pos, hzI⟩
  exact ⟨hz.1 hp, hz.2 hp⟩

theorem actual_interior_weak_density_aemeasurable (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C : Set ℍ) (hI : (interior C).Nonempty)
    (u : Space Gamma C → ℂ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Gamma C hI u) gx gy) :
    AEMeasurable ((interior C).indicator (fun z : ℍ => ENNReal.ofReal (z.im ^ 2 *
      (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2)))) volume := by
  have hx := hw.2.1.aestronglyMeasurable.aemeasurable
  have hy := hw.2.2.1.aestronglyMeasurable.aemeasurable
  let Gx := hx.mk gx
  let Gy := hy.mk gy
  have hcoord : Measurable (fun z : ℍ => (z.re, z.im)) :=
    (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im).measurable
  have hGx : Measurable (fun z : ℍ => Gx (z.re, z.im)) := hx.measurable_mk.comp hcoord
  have hGy : Measurable (fun z : ℍ => Gy (z.re, z.im)) := hy.measurable_mk.comp hcoord
  have hnew : Measurable ((interior C).indicator (fun z : ℍ =>
      ENNReal.ofReal (z.im ^ 2 * (‖Gx (z.re, z.im)‖ ^ 2 + ‖Gy (z.re, z.im)‖ ^ 2)))) := by
    apply Measurable.indicator _ isOpen_interior.measurableSet
    fun_prop
  have hx' := (ae_restrict_iff' (planeInterior_isOpen C).measurableSet).mp hx.ae_eq_mk
  have hy' := (ae_restrict_iff' (planeInterior_isOpen C).measurableSet).mp hy.ae_eq_mk
  apply hnew.aemeasurable.congr
  filter_upwards [upperHalfPlane_ae_of_plane_ae (hx'.and hy')] with z hz
  by_cases hzI : z ∈ interior C
  · rw [indicator_of_mem hzI, indicator_of_mem hzI]
    have hp : (z.re, z.im) ∈ planeInterior C := ⟨z.im_pos, hzI⟩
    dsimp only [Gx, Gy]
    rw [← hz.1 hp, ← hz.2 hp]
  · rw [indicator_of_notMem hzI, indicator_of_notMem hzI]

theorem actual_interior_weak_density_deck_invariant (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C : Set ℍ) (hInv : Invariant Gamma C) (hI : (interior C).Nonempty)
    (u : Space Gamma C → ℂ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Gamma C hI u) gx gy)
    (gamma : Gamma) :
    ∀ᵐ z : ℍ ∂volume,
      (interior C).indicator (fun y : ℍ => ENNReal.ofReal (y.im ^ 2 *
        (‖gx (y.re, y.im)‖ ^ 2 + ‖gy (y.re, y.im)‖ ^ 2))) (gamma • z) =
      (interior C).indicator (fun y : ℍ => ENNReal.ofReal (y.im ^ 2 *
        (‖gx (y.re, y.im)‖ ^ 2 + ‖gy (y.re, y.im)‖ ^ 2))) z := by
  have hweak := actual_domain_weak_deck_covariance Gamma C hInv hI u gx gy hw gamma
  have he := actual_interior_weak_gradient_unique Gamma C hI u _ _ _ _ hweak hw
  have hi (d : Gamma) {z : ℍ} (hz : z ∈ interior C) : d • z ∈ interior C := by
    have hp0 : (z.re, z.im) ∈ planeInterior C := ⟨z.im_pos, hz⟩
    have hp := actual_plane_interior_deck_maps Gamma C hInv d hp0
    rw [moebiusPlane_actual] at hp
    exact hp.2
  filter_upwards [he] with z hz
  by_cases hzI : z ∈ interior C
  · rw [indicator_of_mem (hi gamma hzI), indicator_of_mem hzI]
    have h := actual_moebius_weak_density (gamma : SL(2, ℝ))⁻¹ gx gy (gamma • z)
    simp only [Subgroup.smul_def, inv_smul_smul] at h
    rw [(hz hzI).1, (hz hzI).2] at h
    exact congrArg ENNReal.ofReal h.symm
  · have hn : gamma • z ∉ interior C := by
      intro hm
      exact hzI (by simpa only [inv_smul_smul] using hi gamma⁻¹ hm)
    rw [indicator_of_notMem hn, indicator_of_notMem hzI]

end WP.V5.Stage1.FermiCollar
