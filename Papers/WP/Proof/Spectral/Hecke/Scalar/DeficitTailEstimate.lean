import Papers.WP.Proof.Spectral.Hecke.Profile.EdgeProfileProperties
/-! Squaring the approved ordinary Hecke-exponent remainder produces the
actual deficit tail. No deficit estimate is imported as a new hypothesis. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeScalarProof
open Set Filter Real WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof
open scoped Topology

lemma actual_deficit_tail_estimate :
    ∃ C W:ℝ,0 < C ∧ 2 < W ∧ ∀w:ℝ,W ≤ w →
      |heckeDeficit w-w⁻¹^2| ≤ C*log w/w^3 ∧ heckeDeficit w ≤ (C+1)/w^2 := by
  obtain ⟨_,_,_,_,_,C,W,hC,hW,hTail⟩ := hecke_exponent_estimates
  let D := C*(C+2)
  have hD : 0 < D := by dsimp [D];positivity
  refine ⟨D,W,hD,hW,?_⟩
  intro w hw
  have hwp : 0 < w := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hlog : 0 ≤ log w := log_nonneg hw1
  have hlogup : log w ≤ w := (log_le_sub_one_of_pos hwp).trans (by linarith)
  have hError := hTail w hw
  rw [zpow_neg,zpow_ofNat] at hError
  have hError' : |heckeExponent w-1/2-w⁻¹| ≤ C*log w/w^2 := by
    calc
      _ = |heckeExponent w-(1/2+w⁻¹)| := by congr 1;ring
      _ ≤ C*(w^2)⁻¹*log w := hError
      _ = _ := by ring
  have hδ : 0 < heckeExponent w-1/2 := by linarith [(heckeExponent_bounds_closed w (by linarith)).1]
  have hδUpper : heckeExponent w-1/2 ≤ (C+1)/w := by
    have hUpper := (abs_le.mp hError').2
    have hLogError : C*log w/w^2 ≤ C/w := by
      apply (div_le_iff₀ (sq_pos_of_pos hwp)).mpr
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hlogup hC.le]
    have hi : w⁻¹=1/w := by simp only [one_div]
    rw [hi] at hUpper
    have hcEq : 1/w+C/w=(C+1)/w := by ring
    linarith
  have hSumUpper : heckeExponent w-1/2+w⁻¹ ≤ (C+2)/w := by
    have hi : w⁻¹=1/w := by simp only [one_div]
    rw [hi]
    calc
      _ ≤ (C+1)/w+1/w := by linarith [hδUpper]
      _ = _ := by ring
  have hq : |heckeDeficit w-w⁻¹^2| ≤ D*log w/w^3 := by
    rw [show heckeDeficit w-w⁻¹^2=(heckeExponent w-1/2-w⁻¹)*(heckeExponent w-1/2+w⁻¹) by unfold heckeDeficit;ring,
      abs_mul,abs_of_pos (by positivity : 0 < heckeExponent w-1/2+w⁻¹)]
    calc
      _ ≤ (C*log w/w^2)*((C+2)/w) := mul_le_mul hError' hSumUpper (by positivity) (by positivity)
      _ = _ := by dsimp [D];ring
  refine ⟨hq,?_⟩
  have hSquare := (sq_le_sq₀ hδ.le (by positivity : 0 ≤ (C+1)/w)).mpr hδUpper
  unfold heckeDeficit
  have hNumer : (C+1)^2=D+1 := by dsimp [D];ring
  calc
    _ ≤ ((C+1)/w)^2 := hSquare
    _ = (D+1)/w^2 := by rw [div_pow,hNumer]

end WP.V5.Spectral.HeckeScalarProof
