import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! Smooth cutoffs between the original hyperbolic balls of radii `R`
and `R + 1`, with explicit Euclidean derivative growth. -/

noncomputable section
set_option autoImplicit false

open Filter Metric Set
open scoped ContDiff UpperHalfPlane Topology RealInnerProductSpace

namespace WP.V5.Task2.CriticalMoving.ActualOperator

private theorem smoothTransition_fderiv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖fderiv ℝ Real.smoothTransition x‖ ≤ M := by
  have hC := (Real.smoothTransition.contDiff (n := 1)).continuous_fderiv (by simp)
  obtain ⟨m,hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hC.continuousOn
  refine ⟨max m 0,le_max_right _ _,fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hm x hx).trans (le_max_left _ _)
  · by_cases hx₀ : x < 0
    · have h : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [gt_mem_nhds hx₀] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [h.fderiv_eq,fderiv_fun_const]
      simp
    · have hx₁ : 1 < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt hx₀,h⟩
      have h : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => 1) := by
        filter_upwards [lt_mem_nhds hx₁] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [h.fderiv_eq,fderiv_fun_const]
      simp

private def ballPhase (R : ℝ) (z : ℂ) : ℝ :=
  2 * Real.cosh (R + 1) * z.im - ‖z‖^2 - 1

private theorem ballPhase_upper (R : ℝ) (z : ℍ) :
    ballPhase R (z : ℂ) =
      2 * z.im * (Real.cosh (R + 1) - Real.cosh (dist z UpperHalfPlane.I)) := by
  rw [ballPhase,UpperHalfPlane.cosh_dist',UpperHalfPlane.I_re,UpperHalfPlane.I_im,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  change 2 * Real.cosh (R + 1) * z.im - (z.re * z.re + z.im * z.im) - 1 = _
  field_simp [z.im_ne_zero]
  ring

/-- The flat radius of the literal upstairs ball is at most the exponential
of its hyperbolic radius. -/
theorem norm_coe_le_exp_of_mem_ball_I {R : ℝ} {z : ℍ}
    (hz : z ∈ closedBall UpperHalfPlane.I R) : ‖(z : ℂ)‖ ≤ Real.exp R := by
  have hd := mem_closedBall.mp hz
  have h := UpperHalfPlane.dist_coe_le z UpperHalfPlane.I
  rw [UpperHalfPlane.I_im,one_mul] at h
  have hi : ‖((UpperHalfPlane.I : ℍ) : ℂ)‖ = 1 := by simp
  have hTri := dist_triangle (z : ℂ) ((UpperHalfPlane.I : ℍ) : ℂ) 0
  rw [dist_zero_right,dist_zero_right] at hTri
  linarith only [h,hTri,hi,Real.exp_le_exp.mpr hd]

private theorem cosh_le_exp_of_nonneg {R : ℝ} (hR : 0 ≤ R) : Real.cosh R ≤ Real.exp R := by
  rw [Real.cosh_eq]
  linarith only [Real.exp_le_exp.mpr (neg_le_self hR)]

/-- The exact upstairs cutoffs have value one on the interior ball, support
in the next closed ball, and at most exponential flat derivative growth. -/
theorem exists_upper_ball_cutoff_exponential_derivative :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 ≤ R →
      ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
        tsupport χ ⊆ ((↑) : ℍ → ℂ) '' closedBall UpperHalfPlane.I (R + 1) ∧
        (∀ z : ℍ, z ∈ closedBall UpperHalfPlane.I R → χ (z : ℂ) = 1) ∧
        (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
        (∀ z, ‖fderiv ℝ χ z‖ ≤ B * Real.exp (R + 1)) := by
  obtain ⟨M,hM,hT⟩ := smoothTransition_fderiv_bound
  let d := Real.cosh 1 - 1
  have hd : 0 < d := sub_pos.mpr (Real.one_lt_cosh.mpr (by norm_num))
  refine ⟨4 * M / d,by positivity,fun R hR => ?_⟩
  let X (z : ℂ) := ballPhase R z / d
  let χ := Real.smoothTransition ∘ X
  have hX : ContDiff ℝ ∞ X := by
    have hN : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖^2) := contDiff_id.norm_sq (𝕜 := ℂ)
    exact (((contDiff_const.mul Complex.imCLM.contDiff).sub hN).sub contDiff_const).div_const _
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hX
  let K := ((↑) : ℍ → ℂ) '' closedBall UpperHalfPlane.I (R + 1)
  have hK : IsClosed K := ((isCompact_closedBall _ _).image UpperHalfPlane.continuous_coe).isClosed
  have hSupport : tsupport χ ⊆ K := by
    apply closure_minimal _ hK
    intro z hz
    have hP : 0 < ballPhase R z := by
      have h := not_le.mp (fun h : X z ≤ 0 => hz (Real.smoothTransition.zero_of_nonpos h))
      simpa only [X,lt_div_iff₀ hd,zero_mul] using h
    have hIm : 0 < z.im := by
      by_contra! h
      have hMul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * Real.cosh (R + 1) by positivity) h
      unfold ballPhase at hP
      linarith only [hP,hMul,sq_nonneg ‖z‖]
    let u : ℍ := ⟨z,hIm⟩
    have hCosh : Real.cosh (dist u UpperHalfPlane.I) < Real.cosh (R + 1) := by
      change 0 < ballPhase R (u : ℂ) at hP
      rw [ballPhase_upper] at hP
      exact sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity : 0 < 2 * u.im)).mp hP)
    refine ⟨u,mem_closedBall.mpr (le_of_lt ?_),rfl⟩
    simpa only [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity : 0 ≤ R+1)] using
      Real.cosh_lt_cosh.mp hCosh
  refine ⟨χ,hχ,hSupport,?_,fun z => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_⟩
  · intro z hz
    have hDiff : Real.cosh (R+1) - Real.cosh (dist z UpperHalfPlane.I) ≥ Real.exp R / 2 * d := by
      have hMon : Real.cosh (dist z UpperHalfPlane.I) ≤ Real.cosh R := by
        rw [Real.cosh_le_cosh,abs_of_nonneg dist_nonneg,abs_of_nonneg hR]
        exact mem_closedBall.mp hz
      have hS : 0 ≤ Real.sinh R * Real.sinh 1 := by
        exact mul_nonneg (Real.sinh_nonneg_iff.mpr hR) (by positivity)
      have hCR : Real.exp R / 2 ≤ Real.cosh R := by
        rw [Real.cosh_eq]
        linarith only [Real.exp_pos (-R)]
      have hC := mul_le_mul_of_nonneg_right hCR hd.le
      rw [Real.cosh_add]
      dsimp only [d] at hC ⊢
      linarith only [hC,hMon,hS]
    have hHeight : (Real.exp R)⁻¹ ≤ z.im := by
      have h := UpperHalfPlane.im_div_exp_dist_le UpperHalfPlane.I z
      rw [UpperHalfPlane.I_im,one_div,dist_comm] at h
      exact (inv_le_inv₀ (Real.exp_pos R) (Real.exp_pos _)).mpr
        (Real.exp_le_exp.mpr (mem_closedBall.mp hz)) |>.trans h
    apply Real.smoothTransition.one_of_one_le
    change 1 ≤ ballPhase R (z : ℂ) / d
    rw [le_div_iff₀ hd,one_mul,ballPhase_upper]
    have hL := mul_le_mul_of_nonneg_left hDiff (show 0 ≤ 2 * z.im by positivity)
    have hRhs := mul_le_mul_of_nonneg_right hHeight (show 0 ≤ Real.exp R * d by positivity)
    rw [inv_mul_cancel_left₀ (Real.exp_pos R).ne'] at hRhs
    nlinarith only [hL,hRhs]
  · intro z
    by_cases hz : z ∈ K
    · obtain ⟨u,hu,rfl⟩ := hz
      have hZ := norm_coe_le_exp_of_mem_ball_I hu
      have hI : ‖Complex.imCLM‖ ≤ 1 :=
        Complex.imCLM.opNorm_le_bound zero_le_one fun y => by
          simpa only [Complex.imCLM_apply,Real.norm_eq_abs,one_mul] using Complex.abs_im_le_norm y
      let L := (2 * Real.cosh (R + 1)) • Complex.imCLM
      have hP : HasFDerivAt (ballPhase R) (L - 2 • innerSL ℝ (u : ℂ)) (u : ℂ) := by
        change HasFDerivAt (fun z : ℂ => L z - ‖z‖^2 - 1) (L - 2 • innerSL ℝ (u : ℂ)) (u : ℂ)
        exact (L.hasFDerivAt.sub (hasStrictFDerivAt_norm_sq (u : ℂ)).hasFDerivAt).sub_const 1
      have hXR : fderiv ℝ X (u : ℂ) = d⁻¹ • (L - 2 • innerSL ℝ (u : ℂ)) := by
        have he : X = d⁻¹ • ballPhase R := by
          funext y
          exact div_eq_inv_mul _ _
        rw [he]
        exact (hP.const_smul d⁻¹).fderiv
      have hDer : ‖fderiv ℝ X (u : ℂ)‖ ≤ d⁻¹ * (4 * Real.exp (R + 1)) := by
        rw [hXR,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hd.le)]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
        refine (norm_sub_le _ _).trans ?_
        have hL : ‖L‖ ≤ 2 * Real.exp (R + 1) := by
          rw [show ‖L‖ = (2 * Real.cosh (R+1)) * ‖Complex.imCLM‖ by
            dsimp only [L]; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]]
          exact (mul_le_of_le_one_right (by positivity) hI).trans
            (mul_le_mul_of_nonneg_left (cosh_le_exp_of_nonneg (by positivity)) (by norm_num))
        have hN : ‖2 • innerSL ℝ (u : ℂ)‖ ≤ 2 * Real.exp (R + 1) := by
          rw [two_smul]
          exact (norm_add_le _ _).trans (by rw [innerSL_apply_norm]; linarith only [hZ])
        linarith only [hL,hN]
      have hDiff : Differentiable ℝ Real.smoothTransition :=
        (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      have hdχ := (hDiff (X (u : ℂ))).hasFDerivAt
      rw [show fderiv ℝ χ (u : ℂ) = (fderiv ℝ Real.smoothTransition (X (u : ℂ))).comp
        (fderiv ℝ X (u : ℂ)) from (hdχ.comp (u : ℂ) ((hX.differentiable (by simp) _).hasFDerivAt)).fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (hT _) hDer (norm_nonneg _) hM).trans_eq (by ring))
    · have h0 : χ =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [hK.isOpen_compl.mem_nhds hz] with y hy
        exact image_eq_zero_of_notMem_tsupport (fun h => hy (hSupport h))
      rw [h0.fderiv_eq,fderiv_fun_const]
      simp only [Pi.zero_apply,norm_zero]
      positivity

end WP.V5.Task2.CriticalMoving.ActualOperator
