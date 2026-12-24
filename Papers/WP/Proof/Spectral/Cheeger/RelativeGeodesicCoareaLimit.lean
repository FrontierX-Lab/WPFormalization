import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.NeumannEnergyTarget
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Limit estimates for bounded smooth cutoff errors in the actual weak
Neumann form. The cutoff construction and the coarea inequality are separate. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter MeasureTheory Set
open scoped ENNReal _root_.Topology UpperHalfPlane MatrixGroups
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

private lemma measurable_cutoff_square {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℂ} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    AEMeasurable (fun x => ENNReal.ofReal (‖u x * (a x : ℂ) + v x * (b x : ℂ)‖ ^ 2)) μ :=
  (((hu.mul ((Complex.measurable_ofReal.comp ha).aestronglyMeasurable)).add
    (hv.mul ((Complex.measurable_ofReal.comp hb).aestronglyMeasurable))).norm.pow
    2).aemeasurable.ennreal_ofReal

/-- Vanishing bounded multipliers send fixed (L^2) terms to zero in
square integral. This applies separately to mass and the two gradient
coordinates of an (H^1) cutoff error. -/
theorem cutoff_square_integral_tendsto_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {u v : α → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (a b : ℕ → α → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hbounded : ∀ n, ∀ᵐ x ∂μ, |a n x| ≤ 1 ∧ |b n x| ≤ 1)
    (hzero : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, a n x = 0 ∧ b n x = 0) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (‖u x * (a n x : ℂ) + v x * (b n x : ℂ)‖ ^ 2) ∂μ)
      atTop (𝓝 0) := by
  let bound : α → ℝ := fun x => 2 * (‖u x‖ ^ 2 + ‖v x‖ ^ 2)
  have hi : Integrable bound μ :=
    ((hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).add
      (hv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))).const_mul 2
  have hf : (∫⁻ x, ENNReal.ofReal (bound x) ∂μ) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
      (Eventually.of_forall fun _ => by positivity)).mpr hi
  rw [← lintegral_zero (μ := μ)]
  refine tendsto_lintegral_of_dominated_convergence' (fun x => ENNReal.ofReal (bound x))
    (fun n => measurable_cutoff_square hu.aestronglyMeasurable hv.aestronglyMeasurable
      (ha n) (hb n)) ?_ hf ?_
  · intro n
    filter_upwards [hbounded n] with x hx
    apply ENNReal.ofReal_le_ofReal
    have h₁ : ‖u x * (a n x : ℂ)‖ ≤ ‖u x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_left hx.1 (norm_nonneg (u x))
    have h₂ : ‖v x * (b n x : ℂ)‖ ≤ ‖v x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_left hx.2 (norm_nonneg (v x))
    have hsum := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    have hsq : ‖u x * (a n x : ℂ) + v x * (b n x : ℂ)‖ ^ 2 ≤ (‖u x‖ + ‖v x‖) ^ 2 := by
      gcongr
    dsimp [bound]
    nlinarith [sq_nonneg (‖u x‖ - ‖v x‖)]
  · filter_upwards [hzero] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with n hn
    simp [hn.1, hn.2]

/-- Square mass of the actual cutoff error tends to zero once its values
are bounded in ([0,1]) and it eventually agrees with one at each point. -/
theorem cutoff_mass_error_tendsto_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {u : α → ℂ} (hu : MemLp u 2 μ)
    (χ : ℕ → α → ℝ) (hχ : ∀ n, Measurable (χ n))
    (hbounded : ∀ n, ∀ᵐ x ∂μ, χ n x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, χ n x = 1) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (‖u x * (χ n x : ℂ) - u x‖ ^ 2) ∂μ)
      atTop (𝓝 0) := by
  have hb n : ∀ᵐ x ∂μ, |χ n x - 1| ≤ 1 ∧ |(0 : ℝ)| ≤ 1 := by
    filter_upwards [hbounded n] with x hx
    exact ⟨abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩, by norm_num⟩
  have h0 : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, χ n x - 1 = 0 ∧ (0 : ℝ) = 0 := by
    filter_upwards [hone] with x hx
    exact hx.mono fun n hn => by simp [hn]
  simpa [mul_sub] using cutoff_square_integral_tendsto_zero μ hu
    (MemLp.zero : MemLp (fun _ : α => (0 : ℂ)) 2 μ) (fun n x => χ n x - 1)
    (fun _ _ => 0) (fun n => (hχ n).sub measurable_const) (fun _ => measurable_const) hb h0

/-- The operation compared here is the actual domain-gradient energy. The
factors (y) are exactly the original cotangent weight, and no vanishing
trace on the geodesic boundary is used. -/
theorem domain_cutoff_gradient_error_tendsto_zero
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hI : (interior C).Nonempty)
    (f : Space Γ C → ℂ) (gx gy : Plane → ℂ)
    (q : ℕ → Plane → ℝ) (hq : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (q n))
    (hf : MemLp (fun z : ℍ => domainPlaneLift Γ C hI f (z.re, z.im)) 2
      (volume.restrict (OrbitSurface.fundamentalDomain Γ ∩ C)))
    (hx : MemLp (fun z : ℍ => (z.im : ℂ) * gx (z.re, z.im)) 2
      (volume.restrict (OrbitSurface.fundamentalDomain Γ ∩ C)))
    (hy : MemLp (fun z : ℍ => (z.im : ℂ) * gy (z.re, z.im)) 2
      (volume.restrict (OrbitSurface.fundamentalDomain Γ ∩ C)))
    (hbound : ∀ n, ∀ᵐ z : ℍ ∂volume.restrict (OrbitSurface.fundamentalDomain Γ ∩ C),
      q n (z.re, z.im) ∈ Icc (0 : ℝ) 1 ∧
      |z.im * testX (q n) (z.re, z.im)| ≤ 1 ∧ |z.im * testY (q n) (z.re, z.im)| ≤ 1)
    (hzero : ∀ᵐ z : ℍ ∂volume.restrict (OrbitSurface.fundamentalDomain Γ ∩ C),
      ∀ᶠ n in atTop, q n (z.re, z.im) = 1 ∧
        testX (q n) (z.re, z.im) = 0 ∧ testY (q n) (z.re, z.im) = 0) :
    Tendsto (fun n => domainGradientEnergy Γ C
      (fun p => gx p * (q n p : ℂ) + domainPlaneLift Γ C hI f p * (testX (q n) p : ℂ) - gx p)
      (fun p => gy p * (q n p : ℂ) + domainPlaneLift Γ C hI f p * (testY (q n) p : ℂ) - gy p))
      atTop (𝓝 0) := by
  let μ : Measure ℍ := volume.restrict (OrbitSurface.fundamentalDomain Γ ∩ C)
  let a (n : ℕ) (z : ℍ) := q n (z.re, z.im) - 1
  let b (v : Plane) (n : ℕ) (z : ℍ) := z.im * fderiv ℝ (q n) (z.re, z.im) v
  let F (v : Plane → ℂ) (z : ℍ) := (z.im : ℂ) * v (z.re, z.im)
  let u (z : ℍ) := domainPlaneLift Γ C hI f (z.re, z.im)
  let sq (g : Plane → ℂ) (v : Plane) (n : ℕ) (z : ℍ) :=
    ENNReal.ofReal (‖F g z * (a n z : ℂ) + u z * (b v n z : ℂ)‖ ^ 2)
  have hcoord : Continuous (fun z : ℍ => (z.re, z.im)) :=
    UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im
  have ha (n : ℕ) : Measurable (a n) :=
    (((hq n).continuous.comp hcoord).sub continuous_const).measurable
  have hb (v : Plane) (n : ℕ) : Measurable (b v n) := by
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ (q n) p v) :=
      ((hq n).fderiv_right (by simp)).clm_apply contDiff_const
    exact (UpperHalfPlane.continuous_im.mul (hd.continuous.comp hcoord)).measurable
  have hlim (g : Plane → ℂ) (hg : MemLp (F g) 2 μ) (v : Plane)
      (hboundv : ∀ n, ∀ᵐ z ∂μ, |b v n z| ≤ 1)
      (hzerov : ∀ᵐ z ∂μ, ∀ᶠ n in atTop, b v n z = 0) :
      Tendsto (fun n => ∫⁻ z, sq g v n z ∂μ) atTop (𝓝 0) := by
    apply cutoff_square_integral_tendsto_zero μ hg hf a (b v) ha (hb v)
    · intro n
      filter_upwards [hbound n, hboundv n] with z hz hzv
      exact ⟨abs_le.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hzv⟩
    · filter_upwards [hzero, hzerov] with z hz hzv
      filter_upwards [hz, hzv] with n hn hnv
      exact ⟨sub_eq_zero.mpr hn.1, hnv⟩
  have hlimx := hlim gx hx (1, 0) (fun n => (hbound n).mono fun _ hz => hz.2.1)
      (hzero.mono fun _ hz => hz.mono fun n hn => mul_eq_zero.mpr (Or.inr hn.2.1))
  have hlimy := hlim gy hy (0, 1) (fun n => (hbound n).mono fun _ hz => hz.2.2)
      (hzero.mono fun _ hz => hz.mono fun n hn => mul_eq_zero.mpr (Or.inr hn.2.2))
  have hterm (g : Plane → ℂ) (v : Plane) (n : ℕ) (z : ℍ) :
      z.im ^ 2 *
        ‖g (z.re, z.im) * (q n (z.re, z.im) : ℂ) +
          u z * (fderiv ℝ (q n) (z.re, z.im) v : ℂ) - g (z.re, z.im)‖ ^ 2 =
      ‖F g z * (a n z : ℂ) + u z * (b v n z : ℂ)‖ ^ 2 := by
    rw [show F g z * (a n z : ℂ) + u z * (b v n z : ℂ) =
      (z.im : ℂ) * (g (z.re, z.im) * (q n (z.re, z.im) : ℂ) +
        u z * (fderiv ℝ (q n) (z.re, z.im) v : ℂ) - g (z.re, z.im)) by
          simp only [F, a, b, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
          ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z.im_pos]
    ring
  have hEq (n : ℕ) : domainGradientEnergy Γ C
      (fun p => gx p * (q n p : ℂ) + domainPlaneLift Γ C hI f p * (testX (q n) p : ℂ) - gx p)
      (fun p => gy p * (q n p : ℂ) + domainPlaneLift Γ C hI f p * (testY (q n) p : ℂ) - gy p) =
      (∫⁻ z, sq gx (1, 0) n z ∂μ) + ∫⁻ z, sq gy (0, 1) n z ∂μ := by
    rw [← lintegral_add_left' (measurable_cutoff_square hx.aestronglyMeasurable
      hf.aestronglyMeasurable (ha n) (hb (1, 0) n))]
    apply lintegral_congr
    intro z
    dsimp only [Pi.add_apply, sq]
    rw [← hterm gx (1, 0) n z, ← hterm gy (0, 1) n z, ← ENNReal.ofReal_add (by positivity)
      (by positivity), mul_add]
    rfl
  simp_rw [hEq]
  simpa only [zero_add] using hlimx.add hlimy

end WP.Spectral.RelativeGeodesic
