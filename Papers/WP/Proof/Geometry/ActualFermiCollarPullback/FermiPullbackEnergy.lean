import Papers.WP.Proof.Geometry.ActualFermiCollar.ActualFermiMetric
import Papers.WP.Proof.Geometry.ActualFermiCollar.AngularAverageEnergy

/-! The full-collar inequality for the genuine differential of an upstairs
function. All coefficients come from the actual Fermi point, including the
Jacobian and the physical period-one longitudinal derivative. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane

namespace WP.V5.Stage1.FermiCollar

def fermiPlane (ell : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((fermiPoint p.1 (ell * p.2)).re, (fermiPoint p.1 (ell * p.2)).im)

def fermiRadialVector (ell : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  fermiVelocity p.1 (ell * p.2) 1 0

def fermiAngularVector (ell : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  fermiVelocity p.1 (ell * p.2) 0 ell

def pullbackRadial (f : (ℝ × ℝ) → ℝ) (ell : ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f (fermiPlane ell p) (fermiRadialVector ell p)

def pullbackAngular (f : (ℝ × ℝ) → ℝ) (ell : ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f (fermiPlane ell p) (fermiAngularVector ell p)

/-- The literal determinant of the two actual coordinate derivative vectors. -/
def physicalFermiJacobian (ell : ℝ) (p : ℝ × ℝ) : ℝ :=
  (fermiRadialVector ell p).1 * (fermiAngularVector ell p).2 -
    (fermiAngularVector ell p).1 * (fermiRadialVector ell p).2

theorem physicalFermiJacobian_eq (ell : ℝ) (p : ℝ × ℝ) :
    physicalFermiJacobian ell p = ell * Real.exp (ell * p.2) ^ 2 / Real.cosh p.1 := by
  have hc : Real.cosh p.1 ≠ 0 := ne_of_gt (Real.cosh_pos _)
  unfold physicalFermiJacobian fermiRadialVector fermiAngularVector fermiVelocity
  dsimp only
  simp only [one_mul, zero_mul, zero_add, add_zero]
  field_simp
  congr 1
  nlinarith [Real.cosh_sq_sub_sinh_sq p.1]

theorem physicalFermiJacobian_area_density (ell : ℝ) (p : ℝ × ℝ) :
    physicalFermiJacobian ell p / (fermiPoint p.1 (ell * p.2)).im ^ 2 =
      ell * Real.cosh p.1 := by
  rw [physicalFermiJacobian_eq]
  change (ell * Real.exp (ell * p.2) ^ 2 / Real.cosh p.1) /
    (Real.exp (ell * p.2) / Real.cosh p.1) ^ 2 = _
  field_simp

private theorem clm_plane (L : (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) :
    L p = p.1 * L (1, 0) + p.2 * L (0, 1) := by
  have heq : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
  calc
    L p = L (p.1 • (1, 0) + p.2 • (0, 1)) := congrArg L heq
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

/-- Exact cotangent energy after substitution, not an arbitrary metric field. -/
theorem actual_fermi_cotangent_energy (f : (ℝ × ℝ) → ℝ) (ell : ℝ)
    (hell : ell ≠ 0) (p : ℝ × ℝ) :
    ell * Real.cosh p.1 * pullbackRadial f ell p ^ 2 +
      (ell * Real.cosh p.1)⁻¹ * pullbackAngular f ell p ^ 2 =
    physicalFermiJacobian ell p *
      ((fderiv ℝ f (fermiPlane ell p) (1, 0)) ^ 2 +
        (fderiv ℝ f (fermiPlane ell p) (0, 1)) ^ 2) := by
  unfold pullbackRadial pullbackAngular
  rw [clm_plane _ (fermiRadialVector ell p), clm_plane _ (fermiAngularVector ell p),
    physicalFermiJacobian_eq]
  unfold fermiRadialVector fermiAngularVector fermiVelocity
  dsimp only
  simp only [one_mul, zero_mul, zero_add, add_zero]
  have hc : Real.cosh p.1 ≠ 0 := ne_of_gt (Real.cosh_pos _)
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq p.1]

theorem continuous_fermiPlane (ell : ℝ) : Continuous (fermiPlane ell) := by
  have hz : Continuous (fun p : ℝ × ℝ => fermiPoint p.1 (ell * p.2)) :=
    fermiChart.symm.continuous.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  exact (UpperHalfPlane.continuous_re.comp hz).prodMk
    (UpperHalfPlane.continuous_im.comp hz)

theorem continuous_fermiRadialVector (ell : ℝ) : Continuous (fermiRadialVector ell) := by
  unfold fermiRadialVector fermiVelocity
  simp only [one_mul, zero_mul, add_zero]
  have he : Continuous (fun p : ℝ × ℝ => Real.exp (ell * p.2)) := by fun_prop
  have hc : Continuous (fun p : ℝ × ℝ => Real.cosh p.1) := by fun_prop
  have hs : Continuous (fun p : ℝ × ℝ => Real.sinh p.1) := by fun_prop
  have hne (p : ℝ × ℝ) : Real.cosh p.1 ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt (Real.cosh_pos p.1))
  exact (he.div (hc.pow 2) hne).prodMk ((he.neg.mul hs).div (hc.pow 2) hne)

theorem continuous_fermiAngularVector (ell : ℝ) : Continuous (fermiAngularVector ell) := by
  unfold fermiAngularVector fermiVelocity
  simp only [zero_mul, zero_add]
  have he : Continuous (fun p : ℝ × ℝ => Real.exp (ell * p.2)) := by fun_prop
  have hc : Continuous (fun p : ℝ × ℝ => Real.cosh p.1) := by fun_prop
  have hs : Continuous (fun p : ℝ × ℝ => Real.sinh p.1) := by fun_prop
  have hne (p : ℝ × ℝ) : Real.cosh p.1 ≠ 0 := ne_of_gt (Real.cosh_pos p.1)
  exact (continuous_const.mul ((he.mul hs).div hc hne)).prodMk
    (continuous_const.mul (he.div hc hne))

theorem fermiPlane_radial_derivative (ell r theta : ℝ) :
    HasDerivAt (fun x => fermiPlane ell (x, theta))
      (fermiRadialVector ell (r, theta)) r := by
  convert (fermiPoint_re_radial_derivative r (ell * theta)).prodMk
    (fermiPoint_im_radial_derivative r (ell * theta)) using 1 <;>
    simp [fermiPlane, fermiRadialVector, fermiVelocity]

theorem fermiPlane_angular_derivative (ell r theta : ℝ) :
    HasDerivAt (fun x => fermiPlane ell (r, x))
      (fermiAngularVector ell (r, theta)) theta := by
  have hl := (hasDerivAt_id theta).const_mul ell
  convert ((fermiPoint_re_longitudinal_derivative r (ell * theta)).comp theta hl).prodMk
    ((fermiPoint_im_longitudinal_derivative r (ell * theta)).comp theta hl) using 1 <;>
    simp [fermiPlane, fermiAngularVector, fermiVelocity, mul_comm]

/-- The determinant is built from actual derivatives, not merely assigned chart coefficients. -/
theorem physicalFermiJacobian_eq_derivatives (ell r theta : ℝ) :
    physicalFermiJacobian ell (r, theta) =
      deriv (fun x => (fermiPlane ell (x, theta)).1) r *
        deriv (fun x => (fermiPlane ell (r, x)).2) theta -
      deriv (fun x => (fermiPlane ell (r, x)).1) theta *
        deriv (fun x => (fermiPlane ell (x, theta)).2) r := by
  have hrx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r
    (fermiPlane_radial_derivative ell r theta)
  have hry := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r
    (fermiPlane_radial_derivative ell r theta)
  have htx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt theta
    (fermiPlane_angular_derivative ell r theta)
  have hty := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt theta
    (fermiPlane_angular_derivative ell r theta)
  change HasDerivAt (fun x => (fermiPlane ell (x, theta)).1)
    (fermiRadialVector ell (r, theta)).1 r at hrx
  change HasDerivAt (fun x => (fermiPlane ell (x, theta)).2)
    (fermiRadialVector ell (r, theta)).2 r at hry
  change HasDerivAt (fun x => (fermiPlane ell (r, x)).1)
    (fermiAngularVector ell (r, theta)).1 theta at htx
  change HasDerivAt (fun x => (fermiPlane ell (r, x)).2)
    (fermiAngularVector ell (r, theta)).2 theta at hty
  rw [hrx.deriv, hty.deriv, htx.deriv, hry.deriv]
  rfl

/-- The energy is the actual Euclidean weak-energy density times the actual
coordinate determinant; the Poincare y² and area y^-2 cancel exactly. -/
def actualFermiDirichletEnergy (f : (ℝ × ℝ) → ℝ) (ell R : ℝ) : ℝ :=
  ∫ p, physicalFermiJacobian ell (p.2, p.1) *
    ((fderiv ℝ f (fermiPlane ell (p.2, p.1)) (1, 0)) ^ 2 +
      (fderiv ℝ f (fermiPlane ell (p.2, p.1)) (0, 1)) ^ 2) ∂rectangleMeasure R

theorem fullCollarEnergy_eq_actualFermiDirichletEnergy
    (f : (ℝ × ℝ) → ℝ) (ell R : ℝ) (hell : ell ≠ 0) :
    fullCollarEnergy ell R (pullbackRadial f ell) (pullbackAngular f ell) =
      actualFermiDirichletEnergy f ell R := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => actual_fermi_cotangent_energy f ell hell (p.2, p.1)

/-- The paper lower bound, with genuine differentials of the same C1 function
on H². No smoothness of its zero extension at y=0 is required. -/
theorem actual_fermi_angular_average_energy_bound
    (f : (ℝ × ℝ) → ℝ) (hf : ContDiffOn ℝ 1 f {p | 0 < p.2})
    (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R) :
    conductance ell R *
      (angularAverage (fun p => f (fermiPlane ell p)) R -
        angularAverage (fun p => f (fermiPlane ell p)) (-R)) ^ 2 ≤
      actualFermiDirichletEnergy f ell R := by
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have hmem (p : ℝ × ℝ) : fermiPlane ell p ∈ {p | 0 < p.2} :=
    (fermiPoint p.1 (ell * p.2)).im_pos
  have hcont : Continuous (fun p => f (fermiPlane ell p)) :=
    hf.continuousOn.comp_continuous (continuous_fermiPlane ell) hmem
  have hdcont : Continuous (fun p => fderiv ℝ f (fermiPlane ell p)) :=
    (hf.continuousOn_fderiv_of_isOpen hopen le_rfl).comp_continuous
      (continuous_fermiPlane ell) hmem
  have hrcont : Continuous (pullbackRadial f ell) :=
    hdcont.clm_apply (continuous_fermiRadialVector ell)
  have htcont : Continuous (pullbackAngular f ell) :=
    hdcont.clm_apply (continuous_fermiAngularVector ell)
  have hderiv (r theta : ℝ) : HasDerivAt
      (fun x => f (fermiPlane ell (x, theta))) (pullbackRadial f ell (r, theta)) r :=
    ((hf.differentiableOn (by norm_num)).differentiableAt
      (hopen.mem_nhds (hmem (r, theta)))).hasFDerivAt.comp_hasDerivAt r
        (fermiPlane_radial_derivative ell r theta)
  rw [← fullCollarEnergy_eq_actualFermiDirichletEnergy f ell R (ne_of_gt hell)]
  exact angular_average_energy_bound ell R hell hR _ _ _ hcont hrcont htcont hderiv

end WP.V5.Stage1.FermiCollar
