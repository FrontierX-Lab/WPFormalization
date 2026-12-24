import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualDomainWeakCovariance
import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualInjectiveEnergyBudget

/-! The original weak gradient has a measurable physical density. Its
actual injective-piece energy is bounded by the original SAME fundamental
domain integral. No chart energy or deck covariance is an added premise. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel ConvexDomain

theorem actual_domain_weak_density_aemeasurable (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C : Set ℍ) (hc : IsClosed C) (hI : (interior C).Nonempty)
    (hgeo : LocallyGeodesicBoundary C) (u : Space Gamma C → ℂ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Gamma C hI u) gx gy) :
    AEMeasurable (C.indicator (fun z : ℍ => ENNReal.ofReal (z.im ^ 2 *
      (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2)))) volume := by
  have hx := hw.2.1.aestronglyMeasurable.aemeasurable
  have hy := hw.2.2.1.aestronglyMeasurable.aemeasurable
  let Gx := hx.mk gx
  let Gy := hy.mk gy
  have hcoord : Measurable (fun z : ℍ => (z.re, z.im)) :=
    (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im).measurable
  have hGx : Measurable (fun z : ℍ => Gx (z.re, z.im)) := hx.measurable_mk.comp hcoord
  have hGy : Measurable (fun z : ℍ => Gy (z.re, z.im)) := hy.measurable_mk.comp hcoord
  have hnew : Measurable (C.indicator (fun z : ℍ => ENNReal.ofReal (z.im ^ 2 *
      (‖Gx (z.re, z.im)‖ ^ 2 + ‖Gy (z.re, z.im)‖ ^ 2)))) := by
    apply Measurable.indicator _ hc.measurableSet
    fun_prop
  have hx' := (ae_restrict_iff' (planeInterior_isOpen C).measurableSet).mp hx.ae_eq_mk
  have hy' := (ae_restrict_iff' (planeInterior_isOpen C).measurableSet).mp hy.ae_eq_mk
  have hup := upperHalfPlane_ae_of_plane_ae (hx'.and hy')
  have hboundary := measure_eq_zero_iff_ae_notMem.mp (frontier_volume_zero C hgeo)
  apply hnew.aemeasurable.congr
  filter_upwards [hup, hboundary] with z hz hzb
  by_cases hzC : z ∈ C
  · rw [indicator_of_mem hzC, indicator_of_mem hzC]
    have hzI : z ∈ interior C := by
      by_contra hn
      exact hzb ⟨subset_closure hzC, hn⟩
    have hp : (z.re, z.im) ∈ planeInterior C := ⟨z.im_pos, hzI⟩
    dsimp only [Gx, Gy]
    rw [← hz.1 hp, ← hz.2 hp]
  · rw [indicator_of_notMem hzC, indicator_of_notMem hzC]

theorem actual_domain_injective_piece_energy_le (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C : Set ℍ) (hInv : Invariant Gamma C) (hc : IsClosed C)
    (hI : (interior C).Nonempty) (hgeo : LocallyGeodesicBoundary C)
    (u : Space Gamma C → ℂ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Gamma C hI u) gx gy)
    (S : Set ℍ) (hS : MeasurableSet S) (hSC : S ⊆ C)
    (hinj : InjOn (OrbitSurface.projection Gamma) S) :
    actualWeakPieceEnergy S gx gy ≤ domainGradientEnergy Gamma C gx gy := by
  let f := C.indicator (fun z : ℍ => ENNReal.ofReal (z.im ^ 2 *
    (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2)))
  have hf := actual_domain_weak_density_aemeasurable Gamma C hc hI hgeo u gx gy hw
  have hbudget := actual_injective_lintegral_le_fundamentalDomain Gamma S hS hinj f hf
    (actual_domain_weak_density_deck_invariant Gamma C hInv hI hgeo u gx gy hw)
  have hpiece : (∫⁻ z in S, f z) = actualWeakPieceEnergy S gx gy := by
    apply setLIntegral_congr_fun hS
    intro z hz
    exact indicator_of_mem (hSC hz) _
  have hfull : (∫⁻ z in OrbitSurface.fundamentalDomain Gamma, f z) =
      domainGradientEnergy Gamma C gx gy := by
    dsimp only [f]
    rw [lintegral_indicator hc.measurableSet, Measure.restrict_restrict hc.measurableSet,
      inter_comm C (OrbitSurface.fundamentalDomain Gamma)]
    rfl
  rw [hpiece, hfull] at hbudget
  exact hbudget

end WP.V5.Stage1.FermiCollar
