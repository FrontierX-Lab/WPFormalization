import Papers.WP.Proof.Spectral.Supercritical.RetainedMeanEnergy.WeightedNorm

/-! The genuine weighted complex norm triangle, in the precise lower-bound
form used by the physical core contraction. No factor two is introduced. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace WP.V5.Stage1.ActualRetainedJNorm
open WP.V5.Stage1.RetainedMeanEnergy

theorem finite_retained_mass_lower {I : Type*} [Fintype I]
    (m : I→ℝ) (hm : ∀i,0≤m i) (a c : I→ℂ) (N alpha d : ℝ)
    (hN : 0≤N) (ha : 0≤alpha) (hd : 0≤d)
    (hfull : alpha*N^2≤∑i,m i*‖a i‖^2)
    (hdist : (∑i,m i*‖a i-c i‖^2)≤d*N^2)
    (hbracket : 0≤Real.sqrt alpha-Real.sqrt d) :
    (Real.sqrt alpha-Real.sqrt d)^2*N^2≤∑i,m i*‖c i‖^2 := by
  let M:=∑i,m i*‖c i‖^2
  have hM : 0≤M:=Finset.sum_nonneg (fun i _=>mul_nonneg (hm i) (sq_nonneg _))
  have hsum : (∑i,m i*‖a i‖^2)≤(Real.sqrt M+Real.sqrt (d*N^2))^2 := by
    have hh:=finite_weighted_minkowski m hm c (fun i=>a i-c i) M (d*N^2) hM
      (mul_nonneg hd (sq_nonneg _)) le_rfl hdist
    simpa only [add_sub_cancel] using hh
  have hsqrt : Real.sqrt (d*N^2)=Real.sqrt d*N := by
    rw [Real.sqrt_mul hd,Real.sqrt_sq hN]
  rw [hsqrt] at hsum
  have hleft : (Real.sqrt alpha*N)^2=alpha*N^2 := by
    rw [mul_pow,Real.sq_sqrt ha]
  have hnorm : Real.sqrt alpha*N≤Real.sqrt M+Real.sqrt d*N :=
    (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hN)
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hN))).mp
        (hleft.trans_le (hfull.trans hsum))
  have hlow : (Real.sqrt alpha-Real.sqrt d)*N≤Real.sqrt M := by linarith only [hnorm]
  have hs:=(sq_le_sq₀ (mul_nonneg hbracket hN) (Real.sqrt_nonneg M)).mpr hlow
  simpa only [mul_pow,Real.sq_sqrt hM] using hs

end WP.V5.Stage1.ActualRetainedJNorm
