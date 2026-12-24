import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.ExceptionalScale

/-! The same original primitive saddle gives the parent standard
deviation upper bound used after summing all Appendix R sectors. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace WP.V5.DenseGeometry
open WP.RandomGeometry WP.V5.DenseShifts WP.V5.Stage1.ShortFS3

private theorem lower_mean_variance_window :
    ∃ a : ℝ, 0 < a ∧ a < xCritical ∧ ∀ x ∈ Ioo a xCritical,
      1 ≤ (1-x/xCritical)*Psi x ∧ 1 ≤ (1-x/xCritical)^2*euler Psi x := by
  have he : ∀ᶠ x in 𝓝[<] xCritical,
      1 ≤ (1-x/xCritical)*Psi x ∧ 1 ≤ (1-x/xCritical)^2*euler Psi x := by
    filter_upwards [epsilon_mean_critical.eventually_const_lt (by norm_num : (1:ℝ)<5/4),
      epsilon_sq_variance_critical.eventually_const_lt (by norm_num : (1:ℝ)<5/4)] with t h₁ h₂
    exact ⟨h₁.le,h₂.le⟩
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp he
  let a := max (xCritical/2) (xCritical-δ/2)
  have ha : 0 < a := (half_pos Analysis.xCritical_pos_parameter).trans_le (le_max_left _ _)
  have ha' : a < xCritical := max_lt_iff.mpr
    ⟨half_lt_self Analysis.xCritical_pos_parameter,by linarith⟩
  refine ⟨a,ha,ha',fun x hx => h ?_ hx.2⟩
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx.2)]
  have hb : xCritical-δ/2 ≤ a := le_max_right _ _
  linarith [hx.1]

/-- Uniform two-sided bounds on the original parent standard deviation,
with both the epsilon scale and the physical cusp-to-genus scale. -/
theorem dense_parent_sigma_two_sided :
    ∃ K : ℝ, 0 < K ∧ ∀ g n : ℕ, 2 ≤ g → K*(g:ℝ) ≤ n →
      0 < denseEpsilon g n ∧
      Real.sqrt (g:ℝ) ≤ parentSigma g n*denseEpsilon g n ∧
      parentSigma g n*denseEpsilon g n ≤ 2*Real.sqrt (g:ℝ) ∧
      (n:ℝ)/(4*Real.sqrt (g:ℝ)) ≤ parentSigma g n ∧
      parentSigma g n ≤ 2*(n:ℝ)/Real.sqrt (g:ℝ) := by
  obtain ⟨a,ha,ha',hLower⟩ := lower_mean_variance_window
  obtain ⟨b,hb,hb',hUpper⟩ := ExceptionalBridge.unit_window
  obtain ⟨K,hK,hs⟩ := GenusBridge.saddle_above (max a b) (ha.trans_le (le_max_left _ _))
    (max_lt_iff.mpr ⟨ha',hb'⟩)
  refine ⟨K,hK,?_⟩
  intro g n hg hn
  obtain ⟨hn₂,hx⟩ := hs g n hg hn
  let x := primitiveSaddleX g n
  let ε := denseEpsilon g n
  let σ := parentSigma g n
  obtain ⟨hL,hVarLower⟩ := hLower x ⟨(le_max_left _ _).trans_lt hx.1,hx.2⟩
  obtain ⟨hu,hv⟩ := hUpper x ⟨(le_max_right _ _).trans_lt hx.1,hx.2⟩
  obtain ⟨hNe,hStd,_⟩ := ExceptionalBridge.scale_point g n hg hn₂ hu hv
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).2 hx.2)
  have hG : (2:ℝ) ≤ g := by exact_mod_cast hg
  have hG' : 0 < (g:ℝ) := by linarith
  have hSg : 0 < Real.sqrt (g:ℝ) := Real.sqrt_pos.mpr hG'
  have hGen : 0 ≤ 2*(g:ℝ)-1 := by linarith
  have hxPos : 0 < x := (ha.trans_le (le_max_left a b)).trans hx.1
  have hEuler : 0 ≤ euler Psi x :=
    (mul_pos hxPos (Analysis.Psi_deriv_pos_interior x ⟨hxPos.le,hx.2⟩)).le
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hσSq : σ^2 = (2*(g:ℝ)-1)*euler Psi x := Real.sq_sqrt (mul_nonneg hGen hEuler)
  have hσσ : Real.sqrt (g:ℝ) ≤ σ*ε := by
    apply (sq_le_sq₀ hSg.le (mul_nonneg hσ hε.le)).mp
    rw [Real.sq_sqrt hG'.le,mul_pow,hσSq]
    calc
      (g:ℝ) ≤ (2*(g:ℝ)-1)*1 := by linarith
      _ ≤ (2*(g:ℝ)-1)*(ε^2*euler Psi x) := mul_le_mul_of_nonneg_left hVarLower hGen
      _ = _ := by ring
  have hh := congrArg (fun t : ℝ => ε*t) (source_saddle_spec g n hg hn₂).2
  rw [primitive_complexity g (by omega),Nat.cast_sub (by omega),Nat.cast_one] at hh
  have hE : (g:ℝ) ≤ ε*n := by
    have hL' : 1 ≤ ε*Psi (primitiveSaddleX g n) := hL
    have h := mul_le_mul_of_nonneg_left hL' hGen
    nlinarith only [hε,hG,hh,h]
  refine ⟨hε,hσσ,hStd,?_,?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 4*Real.sqrt (g:ℝ))).mpr
    have hProd : (n:ℝ)*ε ≤ (σ*(4*Real.sqrt (g:ℝ)))*ε := by
      calc
        _ ≤ 4*(g:ℝ) := hNe
        _ = (4*Real.sqrt (g:ℝ))*Real.sqrt (g:ℝ) := by
          rw [mul_assoc,←pow_two,Real.sq_sqrt hG'.le]
        _ ≤ (4*Real.sqrt (g:ℝ))*(σ*ε) := mul_le_mul_of_nonneg_left hσσ (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right hProd hε
  · calc
      σ ≤ (2*Real.sqrt (g:ℝ)*(n:ℝ))/(g:ℝ) := by
        apply (le_div_iff₀ hG').mpr
        exact (mul_le_mul_of_nonneg_left hE hσ).trans
          ((by ring : σ*(ε*n) = (σ*ε)*n).le.trans (mul_le_mul_of_nonneg_right hStd (Nat.cast_nonneg _)))
      _ = _ := by
        field_simp
        exact Real.sq_sqrt hG'.le

/-- The original one-sided consumer follows by projection from the exact
same-saddle two-sided comparison. -/
theorem dense_parent_sigma_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ g n : ℕ, 2 ≤ g → K*(g:ℝ) ≤ n →
      parentSigma g n ≤ 2*(n:ℝ)/Real.sqrt (g:ℝ) := by
  obtain ⟨K,hK,h⟩ := dense_parent_sigma_two_sided
  exact ⟨K,hK,fun g n hg hn => (h g n hg hn).2.2.2.2⟩

end WP.V5.DenseGeometry
