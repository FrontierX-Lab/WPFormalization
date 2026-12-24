import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalRadialCutoffProduct

/-! The same physical radial commutator applies on a genuine cusp
transition, which need only be smooth locally away from the puncture. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private theorem local_real_complex_deriv (m : ℝ → ℝ) (a : ℝ) (h : DifferentiableAt ℝ m a) :
    HasDerivAt (fun x => (m x : ℂ)) ((deriv m a : ℝ) : ℂ) a :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a h.hasDerivAt

/-- The exact original weighted divergence product only needs local
smoothness at the actual physical transition point. -/
theorem physical_radial_divergence_cutoff_product_at
    (m κ : ℝ → ℝ) (u : ℝ → ℂ) (a : ℝ)
    (hm : ContDiffAt ℝ 1 m a) (hκ : ContDiffAt ℝ 2 κ a) (hu : ContDiffAt ℝ 2 u a) :
    deriv (fun x => (m x : ℂ) * deriv (fun y => (κ y : ℂ) * u y) x) a -
      (κ a : ℂ) * deriv (fun x => (m x : ℂ) * deriv u x) a =
    physicalRadialCutoffDifferential (fun x => m x * deriv κ x) u a := by
  let M (x : ℝ) : ℂ := m x
  let C (x : ℝ) : ℂ := κ x
  let B (x : ℝ) := m x * deriv κ x
  let W (x : ℝ) : ℂ := B x
  let J := M * deriv u
  have hm' := hm.differentiableAt (by norm_num)
  have hκ' := (hκ.derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hu' := (hu.derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hC : HasDerivAt C ((deriv κ a : ℝ) : ℂ) a :=
    local_real_complex_deriv κ a (hκ.differentiableAt (by norm_num))
  have hW := local_real_complex_deriv B a (hm'.mul hκ')
  have hJ : DifferentiableAt ℝ J a := (local_real_complex_deriv m a hm').differentiableAt.mul hu'
  have hu₀ := hu.differentiableAt (by norm_num)
  have hFirst : (fun x => M x * deriv (fun y => C y * u y) x) =ᶠ[𝓝 a] W * u + C * J := by
    filter_upwards [hκ.eventually (by norm_num),hu.eventually (by norm_num)] with x hxκ hxu
    have hCx := local_real_complex_deriv κ x (hxκ.differentiableAt (by norm_num))
    rw [deriv_fun_mul hCx.differentiableAt (hxu.differentiableAt (by norm_num)),hCx.deriv]
    simp only [Pi.add_apply,Pi.mul_apply,J,W,B,Complex.ofReal_mul]
    ring
  change deriv (fun x => M x * deriv (fun y => C y * u y) x) a - C a * deriv J a =
    physicalRadialCutoffDifferential B u a
  rw [hFirst.deriv_eq,deriv_add (hW.differentiableAt.mul hu₀) (hC.differentiableAt.mul hJ),
    deriv_mul hW.differentiableAt hu₀,deriv_mul hC.differentiableAt hJ,hW.deriv,hC.deriv]
  simp only [physicalRadialCutoffDifferential,J,W,B,Complex.ofReal_mul,Pi.mul_apply]
  ring

/-- The original physical differential expression after changing to
area coordinates. The angular coefficient is reciprocal to the radial
conductivity. -/
def physicalPinchingLaplacian (ℓ : ℝ) (u : ℝ × ℝ → ℂ) (a t : ℝ) : ℂ :=
  -(deriv (fun x => ((ℓ^2+x^2 : ℝ) : ℂ) * deriv (fun y => u (y,t)) x) a +
    (ℓ^2+a^2)⁻¹ • deriv (deriv (fun y => u (a,y))) t)

/-- In either literal physical model, multiplication by the actual
radial cutoff produces exactly the required first normal kernel factor. -/
theorem physical_pinching_laplacian_cutoff_at (ℓ a t : ℝ) (κ : ℝ → ℝ) (u : ℝ × ℝ → ℂ)
    (hκ : ContDiffAt ℝ 2 κ a) (hu : ContDiffAt ℝ 2 (fun x => u (x,t)) a) :
    physicalPinchingLaplacian ℓ (fun p => (κ p.1 : ℂ) * u p) a t -
      (κ a : ℂ) * physicalPinchingLaplacian ℓ u a t =
    -physicalRadialCutoffDifferential (fun x => (ℓ^2+x^2)*deriv κ x) (fun x => u (x,t)) a := by
  let m (x : ℝ) := ℓ^2+x^2
  let U (x : ℝ) := u (x,t)
  let W (x : ℝ) := u (a,x)
  let C := (κ a : ℂ)
  have hm : ContDiffAt ℝ 1 m a := (contDiff_const.add (contDiff_id.pow 2)).contDiffAt
  have hRadial := physical_radial_divergence_cutoff_product_at m κ U a hm hκ hu
  have hAngular : deriv (deriv (fun x => C * W x)) t = C * deriv (deriv W) t := by
    rw [deriv_const_mul_field',deriv_const_mul_field]
  change -(deriv (fun x => (m x : ℂ) * deriv (fun y => (κ y : ℂ) * U y) x) a +
      (m a)⁻¹ • deriv (deriv (fun x => C * W x)) t) -
    C * -(deriv (fun x => (m x : ℂ) * deriv U x) a + (m a)⁻¹ • deriv (deriv W) t) = _
  rw [hAngular]
  simp only [Complex.real_smul]
  linear_combination -hRadial

end WP.V5.Spectral.SchulzeExact
