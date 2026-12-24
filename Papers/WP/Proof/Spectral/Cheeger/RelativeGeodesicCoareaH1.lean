import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaProduct
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaLimit
import Papers.WP.Proof.Geometry.ActualNeumannRepresentative.DomainRepresentative
import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.ActualDomainInjectiveCell
import Papers.WP.Proof.Geometry.ActualDomainWeakEnergy.DomainWeakEnergy

/-! The (H^1) cutoff step for the actual bordered quotient. The needed
square-integrability is transported from the original form and area. The
geometric construction of the smooth cutoff sequence is a separate step. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter MeasureTheory Set
open scoped ENNReal _root_.Topology UpperHalfPlane MatrixGroups
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hI : (interior C).Nonempty)

local notation "μ" => volume.restrict (OrbitSurface.fundamentalDomain Γ ∩ C)

theorem domain_planeLift_memLp (hInv : Invariant Γ C) (hc : IsClosed C)
    {f : Space Γ C → ℂ} (hf : MemLp f 2 (canonicalArea Γ C)) :
    MemLp (fun z : ℍ => domainPlaneLift Γ C hI f (z.re, z.im)) 2 μ := by
  simp_rw [domainPlaneLift_coords]
  exact actual_domain_memLp_injective_piece Γ C hInv hc (basePoint C hI)
    ((OrbitSurface.measurable_fundamentalDomain Γ).inter hc.measurableSet)
    inter_subset_right ((OrbitSurface.injOn_fundamentalDomain Γ).mono inter_subset_left) hf

private theorem aeStronglyMeasurable_domain_coordinates (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) {g : Plane → ℂ}
    (hg : LocallyIntegrableOn g (planeInterior C) volume) :
    AEStronglyMeasurable (fun z : ℍ => g (z.re, z.im)) μ := by
  let q := hg.aestronglyMeasurable
  have hΩ := (planeInterior_isOpen C).measurableSet
  have hEq := upperHalfPlane_ae_of_plane_ae ((ae_restrict_iff' hΩ).mp q.ae_eq_mk)
  have hCmem : ∀ᵐ z : ℍ ∂μ, z ∈ C :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (ae_restrict_mem hc.measurableSet)
  have hb := measure_eq_zero_iff_ae_notMem.mp (frontier_volume_zero C hgeo)
  have hcoord : Continuous (fun z : ℍ => (z.re, z.im)) :=
    UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im
  apply ((q.measurable_mk.comp hcoord.measurable).aestronglyMeasurable).congr
  filter_upwards [ae_restrict_of_ae hEq, ae_restrict_of_ae hb, hCmem] with z hz hzb hzC
  have hzI : z ∈ interior C := by
    by_contra hn
    exact hzb ⟨subset_closure hzC, hn⟩
  exact (hz ⟨z.im_pos, hzI⟩).symm

/-- Both cotangent-weighted coordinates of an actual finite-energy weak
gradient are square-integrable on its original sheet. -/
theorem domain_weak_gradient_coordinates_memLp (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) {f : Space Γ C → ℂ} {gx gy : Plane → ℂ}
    (hg : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI f) gx gy)
    (hfinite : domainGradientEnergy Γ C gx gy ≠ ⊤) :
    MemLp (fun z : ℍ => (z.im : ℂ) * gx (z.re, z.im)) 2 μ ∧
    MemLp (fun z : ℍ => (z.im : ℂ) * gy (z.re, z.im)) 2 μ := by
  have hmeas {g : Plane → ℂ} (hg' : LocallyIntegrableOn g (planeInterior C) volume) :
      AEStronglyMeasurable (fun z : ℍ => (z.im : ℂ) * g (z.re, z.im)) μ :=
    ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).aestronglyMeasurable).mul
      (aeStronglyMeasurable_domain_coordinates Γ C hc hgeo hg')
  have hMem {g : Plane → ℂ} (hm : LocallyIntegrableOn g (planeInterior C) volume)
      (hbound : ∀ z : ℍ, ‖g (z.re, z.im)‖ ^ 2 ≤ ‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2) :
      MemLp (fun z : ℍ => (z.im : ℂ) * g (z.re, z.im)) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hmeas hm)).mpr
    apply (lintegral_ofReal_ne_top_iff_integrable ((hmeas hm).norm.pow 2)
      (Eventually.of_forall fun _ => sq_nonneg _)).mp
    apply ne_top_of_le_ne_top hfinite
    apply lintegral_mono
    intro z
    apply ENNReal.ofReal_le_ofReal
    change ‖(z.im : ℂ) * g (z.re, z.im)‖ ^ 2 ≤
      z.im ^ 2 * (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z.im_pos, mul_pow]
    exact mul_le_mul_of_nonneg_left (hbound z) (sq_nonneg _)
  exact ⟨hMem hg.2.1 (fun z => le_add_of_nonneg_right (sq_nonneg _)),
    hMem hg.2.2.1 (fun z => le_add_of_nonneg_left (sq_nonneg _))⟩

/-- Once bounded smooth cutoffs on the actual bordered quotient have the
stated eventual identity and derivative bounds, they approximate genuine
weak (H^1) data in square mass and cotangent-weighted square error. -/
theorem actual_domain_weak_h1_cutoff_convergence
    (hInv : Invariant Γ C) (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    {f : Space Γ C → ℂ} (hf : MemLp f 2 (canonicalArea Γ C)) {gx gy : Plane → ℂ}
    (hg : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI f) gx gy)
    (hfinite : domainGradientEnergy Γ C gx gy ≠ ⊤)
    (χ : ℕ → Space Γ C → ℝ) (hχ : ∀ n, Measurable (χ n))
    (q : ℕ → Plane → ℝ) (hq : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (q n))
    (hlift : ∀ n p, p ∈ planeInterior C → ∀ hp : 0 < p.2,
      q n p = χ n (projection Γ C (basePoint C hI) ⟨⟨p.1, p.2⟩, hp⟩))
    (hχbounded : ∀ n, ∀ᵐ x ∂canonicalArea Γ C, χ n x ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ᵐ x ∂canonicalArea Γ C, ∀ᶠ n in atTop, χ n x = 1)
    (hbound : ∀ n, ∀ᵐ z : ℍ ∂μ, q n (z.re, z.im) ∈ Icc (0 : ℝ) 1 ∧
      |z.im * testX (q n) (z.re, z.im)| ≤ 1 ∧ |z.im * testY (q n) (z.re, z.im)| ≤ 1)
    (hzero : ∀ᵐ z : ℍ ∂μ, ∀ᶠ n in atTop, q n (z.re, z.im) = 1 ∧
      testX (q n) (z.re, z.im) = 0 ∧ testY (q n) (z.re, z.im) = 0) :
    let F := fun n x => f x * (χ n x : ℂ)
    let Gx := fun n p => gx p * (q n p : ℂ) + domainPlaneLift Γ C hI f p * (testX (q n) p : ℂ)
    let Gy := fun n p => gy p * (q n p : ℂ) + domainPlaneLift Γ C hI f p * (testY (q n) p : ℂ)
    (∀ n, WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI (F n)) (Gx n) (Gy n)) ∧
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (‖F n x - f x‖ ^ 2) ∂canonicalArea Γ C)
      atTop (𝓝 0) ∧
    Tendsto (fun n => domainGradientEnergy Γ C (Gx n - gx) (Gy n - gy)) atTop (𝓝 0) := by
  obtain ⟨hx, hy⟩ := domain_weak_gradient_coordinates_memLp Γ C hI hc hgeo hg hfinite
  refine ⟨fun n => domain_weakGradient_mul_smooth_cutoff Γ C hI hg (χ n) (q n) (hq n) (hlift n),
    cutoff_mass_error_tendsto_zero _ hf χ hχ hχbounded hχone, ?_⟩
  exact domain_cutoff_gradient_error_tendsto_zero Γ C hI f gx gy q hq
    (domain_planeLift_memLp Γ C hI hInv hc hf) hx hy hbound hzero

end WP.Spectral.RelativeGeodesic
