import Papers.WP.Proof.Spectral.Funnel.Energy.K20HarnackRadial

/-! Positive angular means for the original lifted eigenfunction on any
discrete free quotient. There is no finite-area condition on the quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.AmbientSpectral
open WP.V5.Local WP.V5.Local.Representation WP.Geometry.HyperbolicModel.Axial
open scoped UpperHalfPlane MatrixGroups Topology ContDiff ENNReal

namespace WP.V5.Spectral.FunnelModes.Harnack

private theorem angular_regular (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (ball 0 1)) :
    let F (s θ : ℝ) := f (poincarePolarRadius s • poincarePolarDirection (2 * θ))
    let D (s θ : ℝ) := deriv (F · θ) s
    Continuous (Function.uncurry F) ∧ Continuous (Function.uncurry D) := by
  intro F D
  have hR : ContDiff ℝ (⊤ : ℕ∞) poincarePolarRadius :=
    (Real.contDiff_exp.sub contDiff_const).div (Real.contDiff_exp.add contDiff_const)
      (fun _ => by positivity)
  have hA : ContDiff ℝ (⊤ : ℕ∞) poincarePolarDirection :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) := by
    apply contDiffOn_univ.mp
    refine hf.comp ((hR.comp contDiff_fst).smul
      (hA.comp (contDiff_const.mul contDiff_snd))).contDiffOn ?_
    intro p _
    change poincarePolarRadius p.1 • poincarePolarDirection (2 * p.2) ∈ ball (0 : ℂ) 1
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, norm_poincarePolarDirection,
      mul_one, abs_lt]
    refine ⟨?_, poincarePolarRadius_lt_one p.1⟩
    unfold poincarePolarRadius
    apply (lt_div_iff₀ (by positivity : 0 < Real.exp p.1 + 1)).2
    linarith only [Real.exp_pos p.1]
  have hEq : Function.uncurry D =
      fun p => fderiv ℝ (Function.uncurry F) p (1, 0) := by
    funext p
    have hM : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hF.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hM).deriv
  rw [hEq]
  exact ⟨hF.continuous, (hF.continuous_fderiv (by simp)).clm_apply continuous_const⟩


private theorem angular_integrals (F D : ℝ → ℝ → ℂ) (β : ℝ)
    (hF : Continuous (Function.uncurry F)) (hD : Continuous (Function.uncurry D))
    (hp : ∀ s θ, 0 < (F s θ).re)
    (hd : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun r => ∫ θ in Icc 0 Real.pi, F r θ) (∫ θ in Icc 0 Real.pi, D s θ) s ∧
      HasDerivAt (fun t => Real.sinh t • ∫ θ in Icc 0 Real.pi, D t θ)
        ((-Real.sinh s) • (β • ∫ θ in Icc 0 Real.pi, F s θ)) s) :
    ∃ P : Mean β, ∀ s : ℝ, P.m s = ∫ θ in Icc 0 Real.pi, (F s θ).re := by
  let M (s : ℝ) := ∫ θ in Icc 0 Real.pi, F s θ
  let M' (s : ℝ) := ∫ θ in Icc 0 Real.pi, D s θ
  have hM : Continuous M := continuous_parametric_integral_of_continuous
    (f := F) hF isCompact_Icc
  have hM' : Continuous M' := continuous_parametric_integral_of_continuous
    (f := D) hD isCompact_Icc
  have hc (s : ℝ) : Continuous (F s) := hF.comp (continuous_const.prodMk continuous_id)
  have hReal (s : ℝ) : (M s).re = ∫ θ in Icc 0 Real.pi, (F s θ).re :=
    (Complex.reCLM.integral_comp_comm ((hc s).integrableOn_Icc)).symm
  have hPos (s : ℝ) : 0 < (M s).re := by
    rw [hReal s]
    have h (θ : ℝ) : 0 < (F s θ).re := hp s θ
    rw [integral_pos_iff_support_of_nonneg (fun θ => (h θ).le)
      (Complex.continuous_re.comp (hc s)).integrableOn_Icc]
    have hs : Function.support (fun θ => (F s θ).re) = univ := by
      ext θ
      exact iff_of_true (h θ).ne' (mem_univ _)
    rw [hs, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_pos.mpr Real.pi_pos
  have hdm (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun t => (M t).re) (M' s).re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hd s hs).1
  have hFlux (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun t => Real.sinh t * (M' t).re)
        (-Real.sinh s * (β * (M s).re)) s := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hd s hs).2
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.smul_re, smul_eq_mul] using h
  refine ⟨⟨fun s => (M s).re, fun s => (M' s).re, hPos,
    Complex.continuous_re.comp hM, Complex.continuous_re.comp hM',
    hdm, hFlux⟩, ?_⟩
  intro t
  change (M t).re = _
  exact hReal t

private theorem disk_integrals (f : ℂ → ℂ) (β : ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (ball 0 1)) :
    let F (s θ : ℝ) := f (poincarePolarRadius s • poincarePolarDirection (2 * θ))
    (∀ s θ, 0 < (F s θ).re) →
    (∀ s : ℝ, 0 < s → ∀ θ : ℝ, β • F s θ =
      (-(poincarePolarScale s ^ 2) : ℝ) • Laplacian.laplacian f
        (poincarePolarRadius s • poincarePolarDirection (2 * θ))) →
    ∃ P : Mean β, ∀ s : ℝ, P.m s = ∫ θ in Icc 0 Real.pi, (F s θ).re := by
  intro F hPos hL
  let D (s θ : ℝ) := deriv (F · θ) s
  obtain ⟨hF,hD⟩ := angular_regular f hf
  have hc (s : ℝ) : Continuous (F s) := hF.comp (continuous_const.prodMk continuous_id)
  apply angular_integrals F D β hF hD hPos
  intro s hs
  have h := disk_spherical_darboux_average f hf (fun θ => β • F s θ) hs
    ((hc s).const_smul β).continuousOn (fun θ _ => hL s hs θ)
  dsimp only at h
  rw [integral_smul] at h
  exact h

/-- The real angular integral obeys the divergence equation for the
same eigenvalue on the entire positive radius axis. -/
theorem angular_mean (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (β : ℝ) (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
    (hp : ∀ p, 0 < (u p).re) (z : ℍ) :
    ∃ M : Mean β, ∀ t : ℝ, M.m t = ∫ θ in Icc 0 Real.pi,
      (u (OrbitSurface.projection Γ (modelFrame (z, θ) • axis t))).re := by
  let l := ActualPDE.zeroExtendedLift Γ u
  let f := centeredDiskFunction l z
  let F (s θ : ℝ) := f (poincarePolarRadius s • poincarePolarDirection (2 * θ))
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f (ball 0 1) :=
    contDiffOn_centeredDiskFunction l hu.1.1 z
  have he (s θ : ℝ) : F s θ = u (OrbitSurface.projection Γ (modelFrame (z, θ) • axis s)) := by
    change centeredDiskFunction l z (poincarePolarRadius s • poincarePolarDirection (2 * θ)) = _
    rw [centeredDiskFunction_polar]
    have hPos : 0 < ((modelFrame (z, θ) • axis s : ℍ) : ℂ).im :=
      (modelFrame (z, θ) • axis s : ℍ).im_pos
    simp only [l, ActualPDE.zeroExtendedLift, hPos, dite_eq_left]
  suffices ∃ M : Mean β, ∀ t : ℝ, M.m t = ∫ θ in Icc 0 Real.pi, (F t θ).re by
    simpa only [he] using this
  refine disk_integrals f β hf (fun s θ => ?_) ?_
  · change 0 < (F s θ).re
    rw [he]
    exact hp _
  · intro s hs θ
    have hl := positive_laplacian_centeredDisk_polar l (hu.1.1.of_le (by simp)) z hs θ
    change _ = ActualPDE.positiveHyperbolicExpression Γ u (modelFrame (z, θ) • axis s) at hl
    rw [hu.2, ← he] at hl
    rw [Complex.real_smul]
    exact hl.symm

end WP.V5.Spectral.FunnelModes.Harnack
