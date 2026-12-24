import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The planar logarithmic pole has unit mass in the weak Dirichlet identity.
The polar Jacobian cancels the singularity before any iterated integration. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

private def poleRay (θ : ℝ) : ℂ := Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I

private lemma polePolar (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = r • poleRay θ := by
  simp [Complex.polarCoord_symm_apply, poleRay, Complex.real_smul, mul_add]

private lemma norm_poleRay (r θ : ℝ) (hr : 0 ≤ r) : ‖r • poleRay θ‖ = r := by
  rw [← polePolar, Complex.norm_polarCoord_symm, abs_of_nonneg hr]

private lemma poleDifferential (p z h : ℂ) (hz : z ≠ p) :
    fderiv ℝ (fun w : ℂ => -(2 * Real.pi)⁻¹ * Real.log ‖w - p‖) z h =
      -(2 * Real.pi)⁻¹ * (‖z - p‖ ^ 2)⁻¹ * inner ℝ (z - p) h := by
  have he : (fun w : ℂ => -(2 * Real.pi)⁻¹ * Real.log ‖w - p‖) =
      (fun w : ℂ => (-(2 * Real.pi)⁻¹ / 2) * Real.log (‖w - p‖ ^ 2)) := by
    funext w
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  have hn : ‖z - p‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
  have hf := (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const p).norm_sq.log hn).const_mul
    (-(2 * Real.pi)⁻¹ / 2)
  simp only [id_eq] at hf
  rw [he, hf.fderiv]
  change (-(2 * Real.pi)⁻¹ / 2) *
    ((‖z - p‖ ^ 2)⁻¹ * ((2 : ℕ) • inner ℝ (z - p) h)) = _
  rw [two_smul]
  ring

private lemma poleRadial (p : ℂ) (v : ℂ → ℝ) (r θ : ℝ) (hr : 0 < r) :
    let z := r • poleRay θ + p
    let u := fun w : ℂ => -(2 * Real.pi)⁻¹ * Real.log ‖w - p‖
    r * (fderiv ℝ u z 1 * fderiv ℝ v z 1 +
      fderiv ℝ u z Complex.I * fderiv ℝ v z Complex.I) =
      -(2 * Real.pi)⁻¹ * fderiv ℝ v z (poleRay θ) := by
  dsimp only
  have hz : r • poleRay θ + p ≠ p := by
    intro h
    have hh := norm_poleRay r θ hr.le
    have hzero : r • poleRay θ = 0 := by simpa using congrArg (fun w => w - p) h
    rw [hzero, norm_zero] at hh
    exact hr.ne hh
  rw [poleDifferential p _ 1 hz, poleDifferential p _ Complex.I hz,
    add_sub_cancel_right, norm_poleRay _ _ hr.le]
  have hre : inner ℝ (r • poleRay θ) (1 : ℂ) = r * Real.cos θ := by
    simp [Complex.inner, poleRay, Complex.real_smul, -Complex.ofReal_sin, -Complex.ofReal_cos]
  have him : inner ℝ (r • poleRay θ) Complex.I = r * Real.sin θ := by
    simp [Complex.inner, poleRay, Complex.real_smul, -Complex.ofReal_sin, -Complex.ofReal_cos]
  rw [hre, him]
  simp only [poleRay, map_add, map_smul, smul_eq_mul]
  field_simp
  ring

/-- The fundamental solution of the planar negative Laplacian, with its
Dirichlet pairing evaluated on the original plane and Lebesgue measure. -/
theorem greenPlanePole_integral_all (p : ℂ) (v : ℂ → ℝ)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    let u := fun z : ℂ => -(2 * Real.pi)⁻¹ * Real.log ‖z - p‖
    (∫ z : ℂ, fderiv ℝ u z 1 * fderiv ℝ v z 1 +
      fderiv ℝ u z Complex.I * fderiv ℝ v z Complex.I) = v p := by
  let u := fun z : ℂ => -(2 * Real.pi)⁻¹ * Real.log ‖z - p‖
  let F := fun z : ℂ => fderiv ℝ u z 1 * fderiv ℝ v z 1 +
    fderiv ℝ u z Complex.I * fderiv ℝ v z Complex.I
  let D := fun q : ℝ × ℝ => fderiv ℝ v (q.1 • poleRay q.2 + p) (poleRay q.2)
  have hD : Continuous D := by
    have hw : Continuous poleRay := by unfold poleRay; fun_prop
    exact ((hv.continuous_fderiv one_ne_zero).comp
      ((continuous_fst.smul (hw.comp continuous_snd)).add continuous_const)).clm_apply
        (hw.comp continuous_snd)
  have hk : IsCompact (tsupport v ∪ tsupport (fderiv ℝ v)) :=
    IsCompact.union hc (hc.fderiv ℝ)
  obtain ⟨R, hR, hsub⟩ := hk.isBounded.subset_ball_lt 0 p
  have hout (r θ : ℝ) (hr : R ≤ r) :
      v (r • poleRay θ + p) = 0 ∧ D (r, θ) = 0 := by
    have hn : r • poleRay θ + p ∉ tsupport v ∪ tsupport (fderiv ℝ v) := by
      intro h
      have hh := Metric.mem_ball.mp (hsub h)
      rw [dist_eq_norm, add_sub_cancel_right, norm_poleRay _ _ (hR.le.trans hr)] at hh
      exact hr.not_gt hh
    have h₁ := notMem_tsupport_iff_eventuallyEq.mp
      (show r • poleRay θ + p ∉ tsupport v from fun h => hn (Or.inl h))
    have h₂ := notMem_tsupport_iff_eventuallyEq.mp
      (show r • poleRay θ + p ∉ tsupport (fderiv ℝ v) from fun h => hn (Or.inr h))
    refine ⟨h₁.self_of_nhds, ?_⟩
    change fderiv ℝ v (r • poleRay θ + p) (poleRay θ) = 0
    rw [h₂.self_of_nhds]
    rfl
  have hray (θ : ℝ) : (∫ r in Ioc 0 R, D (r, θ)) = -v p := by
    have hd (r : ℝ) :
        HasDerivAt (fun t : ℝ => v (t • poleRay θ + p)) (D (r, θ)) r := by
      have hpath : HasDerivAt (fun t : ℝ => t • poleRay θ + p) (poleRay θ) r := by
        simpa using (((hasDerivAt_id' r).smul_const (poleRay θ)).add_const p)
      exact (hv.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r hpath
    have hi : IntervalIntegrable (fun t => D (t, θ)) volume 0 R :=
      (hD.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi,
      (hout R θ le_rfl).1, zero_smul, zero_add, zero_sub]
  change (∫ z, F z) = v p
  rw [← integral_add_right_eq_self F p,
    ← Complex.integral_comp_polarCoord_symm (fun z : ℂ => F (z + p))]
  have hpolar : EqOn (fun q : ℝ × ℝ => q.1 • F (Complex.polarCoord.symm q + p))
      (fun q => -(2 * Real.pi)⁻¹ * D q) (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, θ⟩ h
    simp only [polePolar, smul_eq_mul]
    exact poleRadial p v r θ h.1
  rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
    setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpolar, integral_const_mul]
  have hcut : (∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, D q) =
      ∫ q in Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi, D q := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo) (prod_mono Ioc_subset_Ioi_self Subset.rfl)
    rintro ⟨r, θ⟩ ⟨h, h'⟩
    exact (hout r θ (le_of_not_ge fun he => h' ⟨⟨h.1, he⟩, h.2⟩)).2
  have hi : IntegrableOn D (Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
    (hD.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  rw [hcut, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm D (by rwa [Measure.prod_restrict]), show
      (fun θ => ∫ r in Ioc (0 : ℝ) R, D (r, θ)) = (fun _ => -v p) from funext hray,
    setIntegral_const, Real.volume_real_Ioo, max_eq_left (by linarith [Real.pi_pos]),
    smul_eq_mul]
  field_simp
  ring

/-- The same unit-source identity for tests constant near the pole. -/
theorem greenPlanePole_integral (p : ℂ) (v : ℂ → ℝ)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) (_hp : ∀ᶠ z in 𝓝 p, v z = v p) :
    let u := fun z : ℂ => -(2 * Real.pi)⁻¹ * Real.log ‖z - p‖
    (∫ z : ℂ, fderiv ℝ u z 1 * fderiv ℝ v z 1 +
      fderiv ℝ u z Complex.I * fderiv ℝ v z Complex.I) = v p :=
  greenPlanePole_integral_all p v hv hc

end WP.V5.Local.ConformalWitness.AnchoredHull
