import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Physical kernel row matrices determine holomorphy in the original
Hilbert-Schmidt construction by the Banach-valued Cauchy integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Set Filter Metric InnerProductSpace
open scoped Topology ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

/-- A continuous vector family with holomorphic coefficients against a
separating collection has the genuine Banach-valued spectral derivative. -/
theorem analyticOnNhd_of_continuous_separating_coefficients
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (V : Set ℂ) (hV : IsOpen V) (f : ℂ → E) (hf : ContinuousOn f V)
    (L : I → E →L[ℂ] ℂ)
    (hSep : ∀ a b : E, (∀ i, L i a = L i b) → a = b)
    (hHol : ∀ i, DifferentiableOn ℂ (fun z => L i (f z)) V) :
    AnalyticOnNhd ℂ f V := by
  intro z₀ hz₀
  obtain ⟨R,hR,hRV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hz₀)
  let c : ℂ := (2 * Real.pi * Complex.I)⁻¹
  let G (w : ℂ) := c • circleIntegral (fun z => (z-w)⁻¹ • f z) z₀ R
  have hCircle : CircleIntegrable f z₀ R :=
    ((hf.mono hRV).mono sphere_subset_closedBall).circleIntegrable hR.le
  have hAway (z : ℂ) (hz : z ∈ ball z₀ R) : z ∉ sphere z₀ |R| := by
    intro hs
    rw [abs_of_pos hR] at hs
    exact (mem_ball.mp hz).ne (mem_sphere.mp hs)
  have hG : DifferentiableOn ℂ G (ball z₀ R) := by
    intro z hz
    have h := (hasDerivAt_circleIntegral_sub_inv_smul hCircle (hAway z hz)).const_smul c
    exact h.differentiableAt.differentiableWithinAt
  have hEq : EqOn f G (ball z₀ R) := by
    intro w hw
    apply hSep
    intro i
    let g (z : ℂ) := (z-w)⁻¹ • f z
    have hGCircle : CircleIntegrable g z₀ R := by
      simpa only [g,zpow_neg_one] using hCircle.sub_zpow_smul (-1) (hAway w hw)
    have hGInt := (circleIntegrable_iff R).mp hGCircle
    have hL : L i (circleIntegral g z₀ R) =
        circleIntegral (fun z => (z-w)⁻¹ • L i (f z)) z₀ R := by
      simp only [circleIntegral]
      simpa only [map_smul, g] using ((L i).intervalIntegral_comp_comm hGInt).symm
    have hScalar := (hHol i).mono (closure_ball_subset_closedBall.trans hRV)
    have hCauchy := hScalar.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
    change L i (f w) = L i (c • circleIntegral g z₀ R)
    rw [map_smul,hL]
    exact hCauchy.symm
  exact (hG.congr hEq).analyticAt (ball_mem_nhds z₀ hR)

/-- For the signed right kernel in the nested comparison, both parameter
conjugation and operator adjoint are required. Their combination is
holomorphic on the conjugation-invariant spectral domain. -/
theorem analyticOnNhd_conjugated_adjoint {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : Set ℂ) (hV : IsOpen V) (hConj : MapsTo conj V V)
    (A : ℂ → E →L[ℂ] H) (hA : AnalyticOnNhd ℂ A V) :
    AnalyticOnNhd ℂ (fun z => (A (conj z)).adjoint) V := by
  let L (p : E × H) : (H →L[ℂ] E) →L[ℂ] ℂ :=
    (innerSL ℂ p.1).comp ((ContinuousLinearMap.apply ℂ E) p.2)
  have hSep (S T : H →L[ℂ] E) (h : ∀ i, L i S = L i T) : S = T := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    exact h (x,y)
  have hC : ContinuousOn (fun z => (A (conj z)).adjoint) V :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (hA.continuousOn.comp Complex.continuous_conj.continuousOn hConj)
  apply analyticOnNhd_of_continuous_separating_coefficients V hV _ hC L hSep
  intro p z hz
  let F (w : ℂ) := inner ℂ p.2 (A w p.1)
  have hF : DifferentiableAt ℂ F (conj z) := by
    have h := (hA _ (hConj hz)).differentiableAt
    exact (innerSL ℂ p.2).differentiableAt.comp _ (h.clm_apply (differentiableAt_const _))
  have hRead : (fun w => L p ((A (conj w)).adjoint)) = conj ∘ F ∘ conj := by
    funext w
    change inner ℂ p.1 ((A (conj w)).adjoint p.2) = conj (inner ℂ p.2 (A (conj w) p.1))
    rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  rw [hRead]
  exact (differentiableAt_conj_conj_iff.mpr hF).differentiableWithinAt

/-- The literal real initial kernel matrix, once represented by the
original holomorphic operators, determines the complete half-plane. -/
theorem analytic_eqOn_right_halfPlane_of_initial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F G : ℂ → E)
    (hF : AnalyticOnNhd ℂ F {z | (1 / 2 : ℝ) < z.re})
    (hG : AnalyticOnNhd ℂ G {z | (1 / 2 : ℝ) < z.re})
    (hInitial : ∀ r : ℝ, 1 < r → F (r : ℂ) = G (r : ℂ)) :
    EqOn F G {z | (1 / 2 : ℝ) < z.re} := by
  have hTwo : (2 : ℂ) ∈ {z | (1 / 2 : ℝ) < z.re} := by norm_num
  apply hF.eqOn_of_preconnected_of_frequently_eq hG
    (convex_halfSpace_re_gt (1 / 2 : ℝ)).isPreconnected hTwo
  have hCast : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Complex.ofReal_ofNat] using
        (Complex.continuous_ofReal.continuousAt (x := (2 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hR : 2 < r := hr
      change (r : ℂ) ≠ (2 : ℂ)
      intro he
      exact hR.ne' (by exact_mod_cast he)
  apply hCast.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hInitial r ((by norm_num : (1 : ℝ) < 2).trans hr)

end WP.V5.Spectral.SchulzeExact
