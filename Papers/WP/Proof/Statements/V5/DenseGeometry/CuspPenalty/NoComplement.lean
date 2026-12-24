import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.ExceptionalScale

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace WP.V5.DenseGeometry.ExceptionalBridge

/-- Elementary uniform exponential absorption for every fixed positive B,
retaining the exact source real exponent and g=3 endpoint. -/
lemma polynomial_absorption (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : 4*B*ε ≤ 1) (g : ℕ) (hg : 3 ≤ g) :
    (g : ℝ)^2*B^g*Real.rpow ε ((5/2 : ℝ)*(g : ℝ)-4) ≤ 1 := by
  have hgR : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have he : (g : ℝ) ≤ (5/2 : ℝ)*(g : ℝ)-4 := by linarith
  have hp : Real.rpow ε ((5/2 : ℝ)*(g : ℝ)-4) ≤ ε^g := by
    simpa only [Real.rpow_eq_pow,Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_ge hε hε1 he
  have hg2 : (g : ℝ)^2 ≤ (4 : ℝ)^g := by
    have hh : (g : ℝ) ≤ (2 : ℝ)^g := by exact_mod_cast g.lt_two_pow_self.le
    calc
      _ ≤ ((2 : ℝ)^g)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2
      _ = _ := by rw [←pow_mul,Nat.mul_comm g 2,pow_mul];norm_num
  calc
    _ ≤ (g : ℝ)^2*B^g*ε^g := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ (4 : ℝ)^g*B^g*ε^g := by gcongr
    _ = (4*B*ε)^g := by rw [mul_pow,mul_pow]
    _ ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ 4*B*ε) hsmall g

lemma exponent_split (ε : ℝ) (hε : 0 < ε) (g : ℕ) :
    Real.rpow ε ((5/2 : ℝ)*(g : ℝ)-3/2)=
      Real.rpow ε (5/2 : ℝ)*Real.rpow ε ((5/2 : ℝ)*(g : ℝ)-4) := by
  simp only [Real.rpow_eq_pow]
  rw [←Real.rpow_add hε]
  congr 1
  ring

end WP.V5.DenseGeometry.ExceptionalBridge

namespace WP.V5.DenseGeometry

/-- Full original R.16 scalar inequality for every fixed B>0. -/
theorem cusp_penalty_no_positive_complement_scalar_proved (B : ℝ) (hB : 0 < B) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ g₀ : ℕ, ∀ g n : ℕ,
      g₀ ≤ g → K * (g : ℝ) ≤ (n : ℝ) → ∀ u : ℝ, 0 ≤ u →
      (n : ℝ) * parentSigma g n * B ^ g *
        Real.rpow (denseEpsilon g n) ((5 / 2 : ℝ) * (g : ℝ) - 3 / 2) * u ^ 2 ≤
        C * u ^ 2 / Real.sqrt (n : ℝ) := by
  obtain ⟨K,hK,hmaster⟩ := ExceptionalBridge.uniform_master (1/(4*B)) (by positivity)
  refine ⟨16,K,by norm_num,hK,3,?_⟩
  intro g n hg hn u _hu
  obtain ⟨hn2,hε,hε1,hcut,hm⟩ := hmaster g n (by omega) hn
  have hnp : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hroot : 0<Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnp
  have hsmall : 4*B*denseEpsilon g n ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0<4*B)).mp hcut
    nlinarith
  have habsorb := ExceptionalBridge.polynomial_absorption B (denseEpsilon g n) hB hε hε1 hsmall g hg
  have hex := ExceptionalBridge.exponent_split (denseEpsilon g n) hε g
  have hcombined : (n : ℝ)*parentSigma g n*Real.sqrt (n : ℝ)*B^g*
      Real.rpow (denseEpsilon g n) ((5/2 : ℝ)*(g : ℝ)-3/2) ≤ 16 := by
    calc
      _ = ((n : ℝ)*parentSigma g n*Real.sqrt (n : ℝ)*Real.rpow (denseEpsilon g n) (5/2 : ℝ))*
          (B^g*Real.rpow (denseEpsilon g n) ((5/2 : ℝ)*(g : ℝ)-4)) := by rw [hex];ring
      _ ≤ (16*(g : ℝ)^2)*(B^g*Real.rpow (denseEpsilon g n) ((5/2 : ℝ)*(g : ℝ)-4)) :=
        mul_le_mul_of_nonneg_right hm (mul_nonneg (pow_pos hB _).le (Real.rpow_pos_of_pos hε _).le)
      _ = 16*((g : ℝ)^2*B^g*Real.rpow (denseEpsilon g n) ((5/2 : ℝ)*(g : ℝ)-4)) := by ring
      _ ≤ 16*1 := mul_le_mul_of_nonneg_left habsorb (by norm_num)
      _ = _ := by ring
  apply (le_div_iff₀ hroot).mpr
  calc
    _ = ((n : ℝ)*parentSigma g n*Real.sqrt (n : ℝ)*B^g*
        Real.rpow (denseEpsilon g n) ((5/2 : ℝ)*(g : ℝ)-3/2))*u^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcombined (sq_nonneg u)

end WP.V5.DenseGeometry
