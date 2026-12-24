import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaH1
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaLocalProduct

/-! Cutoff convergence for the actual bordered Neumann form with coordinate
lifts smooth only on its open weak-test domain. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter MeasureTheory Set
open scoped ENNReal _root_.Topology UpperHalfPlane MatrixGroups
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

private theorem cutoff_square_integral_tendsto_zero_ae {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {u v : α → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (a b : ℕ → α → ℝ) (ha : ∀ n, AEMeasurable (a n) μ) (hb : ∀ n, AEMeasurable (b n) μ)
    (hbounded : ∀ n, ∀ᵐ x ∂μ, |a n x| ≤ 1 ∧ |b n x| ≤ 1)
    (hzero : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, a n x = 0 ∧ b n x = 0) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal
      (‖u x * (a n x : ℂ) + v x * (b n x : ℂ)‖ ^ 2) ∂μ) atTop (𝓝 0) := by
  let A n := (ha n).mk (a n)
  let B n := (hb n).mk (b n)
  have hA : ∀ n, a n =ᵐ[μ] A n := fun n => (ha n).ae_eq_mk
  have hB : ∀ n, b n =ᵐ[μ] B n := fun n => (hb n).ae_eq_mk
  have hbounded' n : ∀ᵐ x ∂μ, |A n x| ≤ 1 ∧ |B n x| ≤ 1 := by
    filter_upwards [hbounded n, hA n, hB n] with x hx ha' hb'
    simpa only [← ha', ← hb'] using hx
  have hzero' : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, A n x = 0 ∧ B n x = 0 := by
    filter_upwards [hzero, ae_all_iff.mpr hA, ae_all_iff.mpr hB] with x hx ha' hb'
    exact hx.mono fun n hn => by simpa only [← ha' n, ← hb' n] using hn
  have hlim := cutoff_square_integral_tendsto_zero μ hu hv A B
    (fun n => (ha n).measurable_mk) (fun n => (hb n).measurable_mk) hbounded' hzero'
  apply hlim.congr
  intro n
  apply lintegral_congr_ae
  filter_upwards [hA n, hB n] with x ha' hb'
  rw [ha', hb']

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hI : (interior C).Nonempty)

local notation "μ" => volume.restrict (OrbitSurface.fundamentalDomain Γ ∩ C)

private theorem domain_coordinates_aemeasurable (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) {q : Plane → ℝ}
    (hq : ContinuousOn q (planeInterior C)) :
    AEMeasurable (fun z : ℍ => q (z.re, z.im)) μ := by
  have hC : ∀ᵐ z : ℍ ∂μ, z ∈ C :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (ae_restrict_mem hc.measurableSet)
  have hfront := measure_eq_zero_iff_ae_notMem.mp (frontier_volume_zero C hgeo)
  have hInt : ∀ᵐ z : ℍ ∂μ, z ∈ interior C := by
    filter_upwards [hC, ae_restrict_of_ae hfront] with z hz hf
    by_contra hn
    exact hf ⟨subset_closure hz, hn⟩
  have hcoord : Continuous (fun z : ℍ => (z.re, z.im)) :=
    UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im
  have h : ContinuousOn (fun z : ℍ => q (z.re, z.im)) (interior C) :=
    hq.comp hcoord.continuousOn (fun z hz => ⟨z.im_pos, hz⟩)
  have hm : AEMeasurable (fun z : ℍ => q (z.re, z.im)) (Measure.restrict μ (interior C)) :=
    h.aemeasurable isOpen_interior.measurableSet
  simpa only [Measure.restrict_eq_self_of_ae_mem hInt] using hm

private theorem local_cutoff_weighted_error {u g : ℂ} {y q d : ℝ} (hy : 0 < y) :
    y ^ 2 * ‖g * (q : ℂ) + u * (d : ℂ) - g‖ ^ 2 =
      ‖(y : ℂ) * g * ((q - 1 : ℝ) : ℂ) + u * ((y * d : ℝ) : ℂ)‖ ^ 2 := by
  rw [show (y : ℂ) * g * ((q - 1 : ℝ) : ℂ) + u * ((y * d : ℝ) : ℂ) =
    (y : ℂ) * (g * (q : ℂ) + u * (d : ℂ) - g) by push_cast; ring]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, mul_pow]

private theorem domain_local_cutoff_gradient_error_tendsto_zero
    (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    (f : Space Γ C → ℂ) (gx gy : Plane → ℂ) (q : ℕ → Plane → ℝ)
    (hq : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (q n) (planeInterior C))
    (hf : MemLp (fun z : ℍ => domainPlaneLift Γ C hI f (z.re, z.im)) 2 μ)
    (hx : MemLp (fun z : ℍ => (z.im : ℂ) * gx (z.re, z.im)) 2 μ)
    (hy : MemLp (fun z : ℍ => (z.im : ℂ) * gy (z.re, z.im)) 2 μ)
    (hbound : ∀ n, ∀ᵐ z : ℍ ∂μ, q n (z.re, z.im) ∈ Icc (0 : ℝ) 1 ∧
      |z.im * testX (q n) (z.re, z.im)| ≤ 1 ∧ |z.im * testY (q n) (z.re, z.im)| ≤ 1)
    (hzero : ∀ᵐ z : ℍ ∂μ, ∀ᶠ n in atTop, q n (z.re, z.im) = 1 ∧
      testX (q n) (z.re, z.im) = 0 ∧ testY (q n) (z.re, z.im) = 0) :
    Tendsto (fun n => domainGradientEnergy Γ C
      (fun p => gx p * (q n p : ℂ) + domainPlaneLift Γ C hI f p * (testX (q n) p : ℂ) - gx p)
      (fun p => gy p * (q n p : ℂ) + domainPlaneLift Γ C hI f p * (testY (q n) p : ℂ) - gy p))
      atTop (𝓝 0) := by
  let a (n : ℕ) (z : ℍ) := q n (z.re, z.im) - 1
  let b (e : Plane) (n : ℕ) (z : ℍ) := z.im * fderiv ℝ (q n) (z.re, z.im) e
  let W (g : Plane → ℂ) (z : ℍ) := (z.im : ℂ) * g (z.re, z.im)
  let u (z : ℍ) := domainPlaneLift Γ C hI f (z.re, z.im)
  let sq (g : Plane → ℂ) (e : Plane) (n : ℕ) (z : ℍ) :=
    ENNReal.ofReal (‖W g z * (a n z : ℂ) + u z * (b e n z : ℂ)‖ ^ 2)
  have ha n : AEMeasurable (a n) μ :=
    (domain_coordinates_aemeasurable Γ C hc hgeo (hq n).continuousOn).sub aemeasurable_const
  have hb (e : Plane) n : AEMeasurable (b e n) μ := by
    have hD : ContDiffOn ℝ 0 (fderiv ℝ (q n)) (planeInterior C) :=
      (hq n).fderiv_of_isOpen (planeInterior_isOpen C) (by simp)
    exact UpperHalfPlane.continuous_im.measurable.aemeasurable.mul
      (domain_coordinates_aemeasurable Γ C hc hgeo (hD.continuousOn.clm_apply continuousOn_const))
  have hlim (g : Plane → ℂ) (hg : MemLp (W g) 2 μ) (e : Plane)
      (he : ∀ n, ∀ᵐ z : ℍ ∂μ, |b e n z| ≤ 1)
      (hze : ∀ᵐ z : ℍ ∂μ, ∀ᶠ n in atTop, b e n z = 0) :
      Tendsto (fun n => ∫⁻ z, sq g e n z ∂μ) atTop (𝓝 0) := by
    apply cutoff_square_integral_tendsto_zero_ae μ hg hf a (b e) ha (hb e)
    · intro n
      filter_upwards [hbound n, he n] with z hz hzv
      exact ⟨abs_le.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hzv⟩
    · filter_upwards [hzero, hze] with z hz hzv
      filter_upwards [hz, hzv] with n hn hnv
      exact ⟨sub_eq_zero.mpr hn.1, hnv⟩
  have hlimx := hlim gx hx (1, 0) (fun n => (hbound n).mono fun _ hz => hz.2.1)
    (hzero.mono fun _ hz => hz.mono fun _ hn => mul_eq_zero.mpr (Or.inr hn.2.1))
  have hlimy := hlim gy hy (0, 1) (fun n => (hbound n).mono fun _ hz => hz.2.2)
    (hzero.mono fun _ hz => hz.mono fun _ hn => mul_eq_zero.mpr (Or.inr hn.2.2))
  have hmeasx n : AEMeasurable (sq gx (1, 0) n) μ := by
    have hcast {d : ℍ → ℝ} (hd : AEMeasurable d μ) :
        AEMeasurable (fun z => (d z : ℂ)) μ := Complex.measurable_ofReal.comp_aemeasurable hd
    exact (((hx.aemeasurable.mul (hcast (ha n))).add
      (hf.aemeasurable.mul (hcast (hb (1, 0) n)))).norm.pow_const 2).ennreal_ofReal
  have hEq n : domainGradientEnergy Γ C
      (fun p => gx p * (q n p : ℂ) + domainPlaneLift Γ C hI f p * (testX (q n) p : ℂ) - gx p)
      (fun p => gy p * (q n p : ℂ) + domainPlaneLift Γ C hI f p * (testY (q n) p : ℂ) - gy p) =
      (∫⁻ z, sq gx (1, 0) n z ∂μ) + ∫⁻ z, sq gy (0, 1) n z ∂μ := by
    rw [← lintegral_add_left' (hmeasx n)]
    apply lintegral_congr
    intro z
    change ENNReal.ofReal (z.im ^ 2 *
      (‖gx (z.re, z.im) * (q n (z.re, z.im) : ℂ) +
        u z * (testX (q n) (z.re, z.im) : ℂ) - gx (z.re, z.im)‖ ^ 2 +
      ‖gy (z.re, z.im) * (q n (z.re, z.im) : ℂ) +
        u z * (testY (q n) (z.re, z.im) : ℂ) - gy (z.re, z.im)‖ ^ 2)) = _
    rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity),
      local_cutoff_weighted_error z.im_pos, local_cutoff_weighted_error z.im_pos]
    rfl
  simp_rw [hEq]
  simpa only [zero_add] using hlimx.add hlimy

/-- The actual weak Neumann cutoff limit needs smoothness on the test domain
alone. The lift is defined on the entire coordinate plane for the weak form,
and only its values and derivatives in the genuine interior affect the proof. -/
theorem actual_domain_weak_h1_local_cutoff_convergence
    (hInv : Invariant Γ C) (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    {f : Space Γ C → ℂ} (hf : MemLp f 2 (canonicalArea Γ C)) {gx gy : Plane → ℂ}
    (hg : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI f) gx gy)
    (hfinite : domainGradientEnergy Γ C gx gy ≠ ⊤)
    (χ : ℕ → Space Γ C → ℝ) (hχ : ∀ n, Measurable (χ n))
    (q : ℕ → Plane → ℝ) (hq : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (q n) (planeInterior C))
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
  refine ⟨?_, cutoff_mass_error_tendsto_zero _ hf χ hχ hχbounded hχone,
    domain_local_cutoff_gradient_error_tendsto_zero Γ C hI hc hgeo f gx gy q hq
      (domain_planeLift_memLp Γ C hI hInv hc hf) hx hy hbound hzero⟩
  intro n
  apply weakGradientOn_congr (planeInterior_isOpen C).measurableSet
    (weakGradient_mul_smooth_cutoff_on (planeInterior_isOpen C) hg (q n) (hq n))
  intro p hp
  have hp' : 0 < p.2 := hp.choose
  simp only [domainPlaneLift, dite_eq_left hp', hlift n p hp hp']

end WP.Spectral.RelativeGeodesic
