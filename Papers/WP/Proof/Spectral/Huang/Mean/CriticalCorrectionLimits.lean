import Papers.WP.Proof.Spectral.Huang.Mean.ActualCorrectionQuadratic

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External CriticalCountProof Real Filter
open scoped _root_.Topology

/-- Arbitrary genus sequences, allowing every finite prefix; no positivity of
c is required by this scalar consequence of the critical ratio. -/
lemma cusp_quadratic_ratios (g n : ℕ → ℕ) (c : ℝ)
    (hg : Tendsto g atTop atTop)
    (hc : Tendsto (fun i : ℕ => (n i : ℝ) / sqrt (g i : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun i : ℕ => (n i : ℝ) / (g i : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun i : ℕ => (Nat.choose (n i) 2 : ℝ) / (g i : ℝ)) atTop (𝓝 (c^2/2)) := by
  have hgen : Tendsto (fun i : ℕ => (g i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hg
  have hsqrt : Tendsto (fun i : ℕ => sqrt (g i : ℝ)) atTop atTop := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hgen
  have hi : Tendsto (fun i : ℕ => 1/sqrt (g i : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt
  have hfirst : Tendsto (fun i : ℕ => (n i : ℝ)/(g i : ℝ)) atTop (𝓝 0) := by
    convert hc.mul hi using 1
    · funext i
      rw [div_mul_div_comm,mul_one,←pow_two,sq_sqrt (Nat.cast_nonneg (g i))]
    · simp
  have hsquare : Tendsto (fun i : ℕ => (n i : ℝ)^2/(g i : ℝ)) atTop (𝓝 (c^2)) := by
    convert hc.pow 2 using 1
    funext i
    rw [div_pow,sq_sqrt (Nat.cast_nonneg (g i))]
  refine ⟨hfirst,?_⟩
  convert (hsquare.sub hfirst).div_const 2 using 1
  · funext i
    rw [Nat.cast_choose_two]
    ring
  · ring

/-- Generic analytic assembly applied to the LITERAL same-context κ and its
explicit W_i. Convergence of W_i is a premise of this helper, not a claimed
spectral mean theorem; the subsequent smooth-approximation proof must supply it. -/
theorem actual_varying_correction_limit {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (g n : ℕ → ℕ) (c : ℝ)
    (hg : Tendsto g atTop atTop)
    (hc : Tendsto (fun i : ℕ => (n i : ℝ)/sqrt (g i : ℝ)) atTop (𝓝 c))
    (f : ℕ → HuangTestSpace) (v0 v1 v2 : ℝ)
    (h0 : Tendsto (fun i => correctionW0 G H A (f i)) atTop (𝓝 v0))
    (h1 : Tendsto (fun i => correctionW1 G H A (f i)) atTop (𝓝 v1))
    (h2 : Tendsto (fun i => correctionW2 G H A (f i)) atTop (𝓝 v2)) :
    Tendsto (fun i => firstCorrection G H A (n i) (f i)/(g i : ℝ)) atTop
      (𝓝 (c^2/2*v2)) := by
  have hr := cusp_quadratic_ratios g n c hg hc
  have hi : Tendsto (fun i : ℕ => 1/(g i : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp hg : Tendsto (fun i : ℕ => (g i : ℝ)) atTop atTop)
  have h := ((hi.mul h0).add (hr.1.mul h1)).add (hr.2.mul h2)
  convert h using 1
  · funext i
    rw [actual_first_correction_quadratic G H A (n i) (f i)]
    ring
  · ring

/-- Complete fixed-test highest-cusp term for the actual first coefficient.
All lower powers vanish and the exact binomial factor is c²/2. -/
theorem actual_fixed_correction_limit {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (g n : ℕ → ℕ) (c : ℝ)
    (hg : Tendsto g atTop atTop)
    (hc : Tendsto (fun i : ℕ => (n i : ℝ)/sqrt (g i : ℝ)) atTop (𝓝 c))
    (f : HuangTestSpace) :
    Tendsto (fun i => firstCorrection G H A (n i) f/(g i : ℝ)) atTop
      (𝓝 (c^2/2*correctionW2 G H A f)) :=
  actual_varying_correction_limit G H A g n c hg hc (fun _=>f) _ _ _
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

end WP.V5.Spectral.CriticalMeanProof
