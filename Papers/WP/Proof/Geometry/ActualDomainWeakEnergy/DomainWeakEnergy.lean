import Papers.WP.Proof.Geometry.ActualWeakGradient.C1WeakGradient
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ConstantWeakEnergy

/-! The actual domain weak-energy infimum is identified by genuine derivative
uniqueness and zero area of its geodesic boundary. This is not a new Neumann
form/trace field or an admission of a paper comparison. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (hI : (interior C).Nonempty)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem actual_domain_weak_gradient_unique_upstairs (hgeo : LocallyGeodesicBoundary C)
    {u : Space Γ C → ℂ} {gx gy gx' gy' : Plane → ℂ}
    (h : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy)
    (h' : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx' gy') :
    ∀ᵐ z : ℍ ∂volume, z ∈ C → gx (z.re, z.im) = gx' (z.re, z.im) ∧
      gy (z.re, z.im) = gy' (z.re, z.im) := by
  have hopen := planeInterior_isOpen C
  obtain ⟨hx, hy⟩ := weakGradientOn_unique hopen h h'
  have hx' := (ae_restrict_iff' hopen.measurableSet).mp hx
  have hy' := (ae_restrict_iff' hopen.measurableSet).mp hy
  have hup := upperHalfPlane_ae_of_plane_ae (hx'.and hy')
  have hboundary := measure_eq_zero_iff_ae_notMem.mp (frontier_volume_zero C hgeo)
  filter_upwards [hup, hboundary] with z hz hzb
  intro hzC
  have hzI : z ∈ interior C := by
    by_contra hn
    exact hzb ⟨subset_closure hzC, hn⟩
  have hp : (z.re, z.im) ∈ planeInterior C := ⟨z.im_pos, hzI⟩
  exact ⟨hz.1 hp, hz.2 hp⟩

theorem domainGradientEnergy_eq_of_weak_gradients (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C)
    {u : Space Γ C → ℂ} {gx gy gx' gy' : Plane → ℂ}
    (h : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy)
    (h' : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx' gy') :
    domainGradientEnergy Γ C gx gy = domainGradientEnergy Γ C gx' gy' := by
  have hmem : ∀ᵐ z : ℍ ∂volume.restrict (OrbitSurface.fundamentalDomain Γ ∩ C), z ∈ C :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (ae_restrict_mem hc.measurableSet)
  apply lintegral_congr_ae
  filter_upwards [hmem, ae_restrict_of_ae
    (actual_domain_weak_gradient_unique_upstairs Γ C hI hgeo h h')] with z hzC hz
  rw [(hz hzC).1, (hz hzC).2]

/-- The actual Neumann-domain weak infimum, with its full original test formula. -/
theorem domainWeakEnergy_eq_gradientEnergy (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C)
    {u : Space Γ C → ℂ} {gx gy : Plane → ℂ}
    (h : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy) :
    domainWeakEnergy Γ C hI u = domainGradientEnergy Γ C gx gy := by
  apply le_antisymm
  · exact iInf_le_of_le gx (iInf_le_of_le gy (iInf_le_of_le h le_rfl))
  · refine le_iInf fun gx' => le_iInf fun gy' => le_iInf fun h' => ?_
    exact le_of_eq (domainGradientEnergy_eq_of_weak_gradients Γ C hI hc hgeo h h')

/-- An actual C1 domain lift supplies the genuine weak derivatives, rather than
postulating the desired energy as a normal assumption. -/
theorem actual_domain_C1_weak_energy (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (u : Space Γ C → ℂ)
    (hC1 : ContDiffOn ℝ 1 (domainPlaneLift Γ C hI u) (planeInterior C)) :
    domainWeakEnergy Γ C hI u = domainGradientEnergy Γ C
      (fun p => fderiv ℝ (domainPlaneLift Γ C hI u) p (1, 0))
      (fun p => fderiv ℝ (domainPlaneLift Γ C hI u) p (0, 1)) :=
  domainWeakEnergy_eq_gradientEnergy Γ C hI hc hgeo
    (weakGradientOn_of_C1 (planeInterior_isOpen C) _ hC1)

end WP.V5.Stage1.FermiCollar
