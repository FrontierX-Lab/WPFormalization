import Papers.WP.Proof.RandomGeometry.V5Dense.DenseMomentCritical
import Papers.WP.Proof.Statements.V5.DenseGeometry.ScalarDefinitions

noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseM2
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseCapCount WP.HigherOrder.V5
open scoped Topology

theorem momentTwo_zero (P : PsiTheory) : areaMoment P 2 0=1 := by
  simp [areaMoment,general_planar_type_weight_at_zero]

/-- Compact subcritical uniform summability proves actual M2 continuity,
including its removable zero endpoint. -/
theorem momentTwo_continuousOn (P : PsiTheory) :
    ContinuousOn (areaMoment P 2) (Ico (0 : ℝ) xCritical) := by
  intro x hx
  obtain ⟨b,hxb,hbc⟩ := exists_between hx.2
  have hb : 0 < b := hx.1.trans_lt hxb
  have hcont : ContinuousOn (areaMoment P 2) (Icc (0 : ℝ) b) := by
    have he : areaMoment P 2 = fun y : ℝ => ∑' j : ℕ,
        ((j : ℝ)+1)^2*generalPlanarTypeWeight P (j+2) y := funext (areaMoment_two_eq P)
    rw [he]
    apply continuousOn_tsum (fun j => (continuous_const.mul (general_planar_type_weight_continuous P (j+2))).continuousOn)
      (momentTwo_summable P b ⟨hb.le,hbc⟩)
    intro j y hy
    change ‖((j : ℝ)+1)^2*generalPlanarTypeWeight P (j+2) y‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (general_planar_type_weight_nonneg P _ _ hy.1)),general_planar_type_weight_add_two,
      general_planar_type_weight_add_two]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2 _) (primitive_planar_weight_nonneg P j)
  apply (hcont x ⟨hx.1,hxb.le⟩).tendsto.mono_left
  apply le_inf nhdsWithin_le_nhds
  apply le_principal_iff.mpr
  filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hxb).filter_mono nhdsWithin_le_nhds] with y hy hyb
  exact ⟨hy.1,hyb.le⟩

theorem momentTwo_tendsto_atTop (P : PsiTheory) :
    Tendsto (areaMoment P 2) (𝓝[<] xCritical) atTop := by
  obtain ⟨d⟩ := Analysis.exists_criticalFoldData
  have hroot : Tendsto (fun x : ℝ => Real.sqrt (1-x/xCritical)) (𝓝[<] xCritical) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨critical_sqrt_tendsto_zero,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one Analysis.critical_x_pos).mpr hx))
  have hC : 0 < 2 / d.c := div_pos (by norm_num) d.c_pos
  have ht := (sqrt_deficit_momentTwo P d).pos_mul_atTop hC
    (tendsto_inv_nhdsGT_zero.comp hroot)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hε : 0 < 1-x/xCritical := sub_pos.mpr ((div_lt_one Analysis.critical_x_pos).mpr hx)
  simp only [Function.comp_apply]
  field_simp [(Real.sqrt_pos.mpr hε).ne']

/-- Ordinary real cusp derivatives of the actual analytic Phi function. -/
theorem markedF_real_hasDerivAt (P : PsiTheory) (g p : ℕ) (x : ℝ)
    (hx : x ∈ Ioo (0 : ℝ) xCritical) :
    HasDerivAt (markedF P g p) (markedF P g (p+1) x) x := by
  have hn : ‖(x : ℂ)‖ < xCritical := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1] using hx.2
  have hp : AnalyticAt ℂ (iteratedDeriv p (Phi P g)) (x : ℂ) := by
    simpa only [iteratedDeriv_eq_iterate] using (Phi_analyticAt_open_disk P g _ hn).iterated_deriv p
  unfold markedF
  simpa only [iteratedDeriv_succ] using hp.differentiableAt.hasDerivAt.real_of_complex

/-- The paper's differential form of the same original M2. -/
theorem momentTwo_euler_identity (P : PsiTheory) (x : ℝ)
    (hx : x ∈ Ioo (0 : ℝ) xCritical) :
    areaMoment P 2 x =
      2*eulerMinusIdentity (eulerMinusIdentity (markedF P 0 1)) x/x^2 := by
  have hf1 := markedF_real_hasDerivAt P 0 1 x hx
  have hf2 := markedF_real_hasDerivAt P 0 2 x hx
  have hlocal : eulerMinusIdentity (markedF P 0 1) =ᶠ[𝓝 x]
      (fun y => y*markedF P 0 2 y-markedF P 0 1 y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    change y*deriv (markedF P 0 1) y-markedF P 0 1 y = _
    rw [(markedF_real_hasDerivAt P 0 1 y hy).deriv]
  have hder := ((hasDerivAt_id x).mul hf2).sub hf1
  have hder' : HasDerivAt (fun y => y*markedF P 0 2 y-markedF P 0 1 y)
      (x*markedF P 0 3 x) x := by
    simpa only [Pi.sub_def,Pi.mul_def,id_eq,Nat.reduceAdd,one_mul,add_sub_cancel_left] using hder
  have heder := hlocal.deriv_eq.trans hder'.deriv
  rw [momentTwo_generating_identity P x hx]
  unfold eulerMinusIdentity euler at heder ⊢
  rw [heder,hf1.deriv]
  field_simp [hx.1.ne']
  ring

/-- The real inverse-branch formula retains the exact physical w_k factor2. -/
theorem momentTwo_inverse_identity (P : PsiTheory) (x : ℝ)
    (hx : x ∈ Ioo (0 : ℝ) xCritical) :
    areaMoment P 2 x = 2/a (inverseY x)-2*inverseY x/x+generalPlanarTotalWeight P x := by
  have hY := congrArg Complex.re (PositiveConvolution.planarInverse_ofReal P x ⟨hx.1.le,hx.2⟩)
  have hV := congrArg Complex.re (PositiveConvolution.planarThird_ofReal P x ⟨hx.1.le,hx.2⟩)
  change markedF P 0 2 x=inverseY x at hY
  change markedF P 0 3 x=(a (inverseY x))⁻¹ at hV
  rw [momentTwo_generating_identity P x hx,hY,hV,
    ← general_planar_total_weight_eq_phi_first P x hx]
  ring

/-- Whole actual super-moment identity: summability, continuity at zero,
both differential and inverse formulas, and critical divergence. -/
theorem super_moment_identity_proved (P : PsiTheory) :
    (∀ x ∈ Ico (0 : ℝ) xCritical,
      Summable (fun j : ℕ => Real.rpow ((j : ℝ)+1) 2*generalPlanarTypeWeight P (j+2) x)) ∧
    ContinuousOn (areaMoment P 2) (Ico (0 : ℝ) xCritical) ∧
    areaMoment P 2 0=1 ∧
    (∀ x ∈ Ioo (0 : ℝ) xCritical,
      areaMoment P 2 x=2*eulerMinusIdentity (eulerMinusIdentity (markedF P 0 1)) x/x^2 ∧
      areaMoment P 2 x=2/a (inverseY x)-2*inverseY x/x+generalPlanarTotalWeight P x) ∧
    Tendsto (areaMoment P 2) (𝓝[<] xCritical) atTop := by
  refine ⟨?_,momentTwo_continuousOn P,momentTwo_zero P,
    fun x hx => ⟨momentTwo_euler_identity P x hx,momentTwo_inverse_identity P x hx⟩,momentTwo_tendsto_atTop P⟩
  intro x hx
  apply (momentTwo_summable P x hx).congr
  intro j
  congr 1
  exact (Real.rpow_two _).symm

#print axioms momentTwo_zero
#print axioms momentTwo_continuousOn
#print axioms momentTwo_tendsto_atTop
#print axioms markedF_real_hasDerivAt
#print axioms momentTwo_euler_identity
#print axioms momentTwo_inverse_identity
#print axioms super_moment_identity_proved
end WP.V5.DenseM2
