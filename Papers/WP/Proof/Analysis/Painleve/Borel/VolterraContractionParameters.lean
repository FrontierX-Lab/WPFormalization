import Mathlib

noncomputable section
namespace WP.Analysis.PainleveBorel

lemma exists_volterra_parameters (M R : ℝ) (hM : 0<M) (hR : 0<R) :
    ∃ ρ : ℝ, 0<ρ ∧ ∃ b : ℝ, 0<b ∧
      M*R*ρ≤1/4 ∧ M*R/b≤1/4 ∧ M*(6*(196/1875)/b^3)≤ρ/2 := by
  let ρ : ℝ := 1/(4*M*R)
  let b : ℝ := 1+4*M*R+48*(196/1875)*M^2*R
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hb1 : 1≤b := by
    have hnn : 0≤4*M*R+48*(196/1875)*M^2*R := by positivity
    dsimp [b]
    linarith
  have hb : 0<b := lt_of_lt_of_le (by norm_num) hb1
  have hpow : b≤b^3 := le_self_pow₀ hb1 (by norm_num)
  refine ⟨ρ,hρ,b,hb,?_,?_,?_⟩
  · dsimp [ρ]
    have he : M*R*(1/(4*M*R))=(1/4:ℝ) := by field_simp
    exact he.le
  · apply (div_le_iff₀ hb).mpr
    dsimp [b]
    nlinarith [sq_nonneg M, mul_pos hM hR]
  · rw [show M*(6*(196/1875)/b^3)=(6*(196/1875)*M)/b^3 by ring]
    dsimp [ρ]
    rw [div_div]
    apply (div_le_div_iff₀ (pow_pos hb 3) (by positivity : 0<4*M*R*2)).mpr
    have hbl : 48*(196/1875)*M^2*R≤b := by
      dsimp [b]
      nlinarith [mul_pos hM hR]
    nlinarith

end WP.Analysis.PainleveBorel
