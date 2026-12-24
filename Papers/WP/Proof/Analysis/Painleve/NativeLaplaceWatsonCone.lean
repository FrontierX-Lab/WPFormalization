import Papers.WP.Proof.Analysis.Painleve.NativeLaplaceWatsonMoment

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set

/-- Every fixed Taylor order has a genuine Watson estimate uniformly on a
closed convergence cone of the original complex Laplace integral. -/
theorem nativeLaplace_uniform_cone_watson (M : ℕ) {u : ℂ}
    (hu : ‖u‖ = 1) (him : u.im ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t : ℝ, R ≤ t → ∀ x : ℂ, c*t ≤ (x*u).re →
      x ∈ nativeLaplaceDomain u ∧
        ‖nativeLaplace u x - nativeTaylorPolynomial M x‖ ≤ C*Real.rpow t (-((M+1 : ℕ) : ℝ)) := by
  let b := rayVolterraWeight (2/|u.im|)
  have hb : 0 < b := by dsimp [b, rayVolterraWeight]; positivity
  let C := 2^(M+1)*rayTaylorConstant u M*(M.factorial : ℝ)/c^(M+1)
  let R := 2*b/c+1
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (mul_pos (mul_pos (by positivity) (rayTaylorConstant_pos u M))
      (by positivity)) (pow_pos hc _)
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨C,R,hC,hR,?_⟩
  intro t ht x hx
  have ht0 : 0 < t := hR.trans_le ht
  have hprod : 2*b+c ≤ t*c := by
    have hh := mul_le_mul_of_nonneg_right ht hc.le
    dsimp [R] at hh
    rw [add_mul, div_mul_cancel₀ _ hc.ne', one_mul] at hh
    exact hh
  have hd : 0 < (x*u).re-b := by nlinarith
  have hdom : x ∈ nativeLaplaceDomain u := sub_pos.mp hd
  refine ⟨hdom,(nativeLaplace_watson_bound M hu him hdom).trans ?_⟩
  have hhalf : t*c/2 ≤ (x*u).re-b := by nlinarith
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ t*c/2) hhalf (M+1)
  have hnum : 0 ≤ rayTaylorConstant u M*(M.factorial : ℝ) := by
    exact mul_nonneg (rayTaylorConstant_pos u M).le (Nat.cast_nonneg _)
  have hsmall : 0 < (t*c/2)^(M+1) := by positivity
  apply (div_le_div_of_nonneg_left hnum hsmall hp).trans_eq
  dsimp [C]
  rw [Real.rpow_neg ht0.le, Real.rpow_natCast]
  rw [div_pow, mul_pow]
  field_simp

end WP.Analysis.PainleveBorel
