import Math.Analysis.CompactPositiveMinmax.ComplexLocalRellich

/-! A concrete finite grid detects a complex smooth family whose derivative
and mass bounds hold on all its linear combinations. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Metric Set
open scoped ContDiff

namespace WP.Analysis.CompactMinmax

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem integral_sq_le_of_zero_cube_integrals
    (g : Plane → ℝ) (hg : ContDiff ℝ 1 g) {R η D : ℝ} (hη : 0 < η) (hD : 0 ≤ D)
    (hS : tsupport g ⊆ closedBall 0 R) (hDeriv : (∫ x, ‖fderiv ℝ g x‖^2) ≤ D^2)
    (K : Finset (Fin 2 → ℤ)) (hK : closedBall (0 : Plane) R ⊆ ⋃ k ∈ K, cube η k)
    (hZero : ∀ k ∈ K, (∫ x in cube η k, g x) = 0) :
    (∫ x, (g x)^2) ≤ 8 * D^2 * η^2 := by
  have hComp : HasCompactSupport g :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hS
  have hLp : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hComp
  let u : EucL2 2 := hLp.toLp g
  have hu : (u : Plane → ℝ) =ᵐ[volume] g := hLp.coeFn_toLp
  have hSupp : ∀ᵐ x ∂volume, x ∉ (⋃ k ∈ K, cube η k) → u x = 0 := by
    filter_upwards [hu] with x hx hOut
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport (fun h => hOut (hK (hS h)))
  have hMod (a : Plane) : ‖transL2 a u - u‖ ≤ D * ‖a‖ := by
    have hShift := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp hu
    have hSq : ‖transL2 a u - u‖^2 = ∫ x, (g (x + a) - g x)^2 := by
      rw [norm_sq_transL2_sub]
      apply integral_congr_ae
      filter_upwards [hu,hShift] with x hx hx'
      change u (x + a) = g (x + a) at hx'
      rw [hx,hx']
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))).mp
    rw [hSq,mul_pow,mul_comm (D^2)]
    exact (integral_sq_sub_translation_le hg hComp a).trans
      (mul_le_mul_of_nonneg_left hDeriv (sq_nonneg _))
  have hAvg : avg η K u = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hInt : (∫ x in cube η k, u x) = ∫ x in cube η k, g x :=
      integral_congr_ae (hu.filter_mono (ae_mono Measure.restrict_le_self))
    simp [cubeCoef,hInt,hZero k hk]
  have hBound := norm_sq_sub_avg_le_const hη hSupp hMod
  rw [hAvg,sub_zero,norm_sq_eq_integral_sq] at hBound
  simpa only [Function.comp_apply,show (2 : ℝ)^2 * (2 : ℕ) = 8 by norm_num] using
    (integral_congr_ae (hu.fun_comp fun r : ℝ => r^2)).symm.trans_le hBound

/-- A uniform energy bound on a complex linear family and a lower bound on
its original mass make the coordinate integrals on a sufficiently fine
grid injective. -/
theorem finrank_le_cube_card_of_complex_smooth_energy
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (F : X →ₗ[ℂ] (Plane → ℂ)) (R η Λ a : ℝ) (hη : 0 < η) (hΛ : 0 ≤ Λ)
    (hError : 16 * Λ^2 * η^2 < a^2)
    (hSmooth : ∀ x, ContDiff ℝ 1 (F x))
    (hSupport : ∀ x, tsupport (F x) ⊆ closedBall 0 R)
    (hEnergy : ∀ x, (∫ y, ‖fderiv ℝ (F x) y‖^2) ≤ (Λ * ‖x‖)^2)
    (hMass : ∀ x, a^2 * ‖x‖^2 ≤ ∫ y, ‖F x y‖^2) :
    Module.finrank ℂ X ≤
      (Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(⌈R / η⌉ + 1)) (⌈R / η⌉ + 1))).card := by
  classical
  let K := Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(⌈R / η⌉ + 1)) (⌈R / η⌉ + 1))
  have hK := closedBall_subset_iUnion_cube (n := 2) hη R
  have hCompact (x : X) : HasCompactSupport (F x) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hSupport x)
  have hI (x : X) : Integrable (F x) :=
    (hSmooth x).continuous.integrable_of_hasCompactSupport (hCompact x)
  let T : X →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun x k => ∫ y in cube η k.val, F x y
      map_add' := by
        intro x y
        funext k
        simp only [map_add, Pi.add_apply]
        exact integral_add (hI x).integrableOn (hI y).integrableOn
      map_smul' := by
        intro c x
        funext k
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
        exact integral_smul c _ }
  have hInjective : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have hZero (k : Fin 2 → ℤ) (hk : k ∈ K) : (∫ y in cube η k, F x y) = 0 :=
      congrFun (LinearMap.mem_ker.mp hx) ⟨k,hk⟩
    have hPart (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
        (∫ y, (L (F x y))^2) ≤ 8 * (Λ * ‖x‖)^2 * η^2 := by
      let g := L ∘ F x
      have hg : ContDiff ℝ 1 g := L.contDiff.comp (hSmooth x)
      have hS : tsupport g ⊆ tsupport (F x) := tsupport_comp_subset L.map_zero _
      have hComp : HasCompactSupport g := (hCompact x).of_isClosed_subset (isClosed_tsupport _) hS
      have hD : ∫ y, ‖fderiv ℝ g y‖^2 ≤ (Λ * ‖x‖)^2 := by
        refine (integral_mono (integrable_sq_norm_fderiv hg hComp)
          (integrable_sq_norm_fderiv (hSmooth x) (hCompact x)) fun y => ?_).trans (hEnergy x)
        have h := L.hasFDerivAt.comp y (((hSmooth x).differentiable (by simp) y).hasFDerivAt)
        rw [h.fderiv]
        exact pow_le_pow_left₀ (norm_nonneg _) ((L.opNorm_comp_le _).trans
          (mul_le_of_le_one_left (norm_nonneg _) hL)) 2
      apply integral_sq_le_of_zero_cube_integrals g hg hη (mul_nonneg hΛ (norm_nonneg _))
        (hS.trans (hSupport x)) hD K hK
      intro k hk
      change (∫ y in cube η k, L (F x y)) = 0
      rw [L.integral_comp_comm ((hI x).integrableOn (s := cube η k)), hZero k hk, map_zero]
    have hRe : ‖Complex.reCLM‖ ≤ 1 :=
      Complex.reCLM.opNorm_le_bound zero_le_one fun y => by
        simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm y
    have hIm : ‖Complex.imCLM‖ ≤ 1 :=
      Complex.imCLM.opNorm_le_bound zero_le_one fun y => by
        simpa only [Complex.imCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_im_le_norm y
    have hC (L : ℂ →L[ℝ] ℝ) : Integrable (fun y => (L (F x y))^2) :=
      ((L.continuous.comp (hSmooth x).continuous).pow 2).integrable_of_hasCompactSupport <| by
        have hs : HasCompactSupport (L ∘ F x) :=
          (hCompact x).of_isClosed_subset (isClosed_tsupport _) (tsupport_comp_subset L.map_zero _)
        apply hs.mono'
        intro y hy
        apply subset_tsupport _
        intro hz
        apply hy
        change (L (F x y))^2 = 0
        change L (F x y) = 0 at hz
        rw [hz,zero_pow (by decide)]
    have hSplit : (∫ y, ‖F x y‖^2) =
        (∫ y, ((F x y).re)^2) + ∫ y, ((F x y).im)^2 := by
      have h := integral_add (hC Complex.reCLM) (hC Complex.imCLM)
      change (∫ y, ((F x y).re)^2 + ((F x y).im)^2) =
        (∫ y, ((F x y).re)^2) + ∫ y, ((F x y).im)^2 at h
      rw [← h]
      apply integral_congr_ae
      apply ae_of_all
      intro y
      change ‖F x y‖^2 = ((F x y).re)^2 + ((F x y).im)^2
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      ring
    have hBound := hMass x
    rw [hSplit] at hBound
    have hr := hPart Complex.reCLM hRe
    have hi := hPart Complex.imCLM hIm
    change (∫ y, ((F x y).re)^2) ≤ _ at hr
    change (∫ y, ((F x y).im)^2) ≤ _ at hi
    have hGap : (a^2 - 16 * Λ^2 * η^2) * ‖x‖^2 ≤ 0 := by
      nlinarith only [hBound, hr, hi]
    have hSq : ‖x‖^2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hGap (sub_pos.mpr hError)) (sq_nonneg _)
    rw [Submodule.mem_bot]
    by_contra h
    exact (pow_pos (norm_pos_iff.mpr h) 2).ne' hSq
  simpa only [Module.finrank_pi,Fintype.card_coe] using
    (LinearMap.finrank_le_finrank_of_injective hInjective)

end WP.Analysis.CompactMinmax
