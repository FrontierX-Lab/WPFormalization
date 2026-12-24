import Papers.WP.Proof.External.Painleve
import Papers.WP.Proof.External.PainleveDefinitions

/-! The source's literal positive Gamma conversion factor. This ordinary
formula is definitionally the frozen public pureXi after expanding the
already fixed Stokes amplitude; no bound is part of the definition. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5

def actualPureXi (g : ℕ) : ℝ :=
  External.stokesAmplitude *
    ((4 : ℝ)^g*15^(3*g-3)*2^(2*g)*Real.Gamma (3*(g : ℝ)-2)*
      Real.Gamma (2*(g : ℝ)-1/2)) /
    (3^(5*g-5)*Real.Gamma (5*(g : ℝ)-5)*(5*(g : ℝ)-5)*(5*(g : ℝ)-3)*
      Real.rpow External.painleveAction (2*(g : ℝ)-1/2))

lemma pureXi_exact_iz_conversion (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    External.phiCoefficient g = -(2 : ℝ)^g*(zeroInstantonCoefficient g : ℝ) ∧
    Real.pi*pureC P g (List.replicate (3*g-3) 2) =
      External.normalizedZeroInstanton g*actualPureXi g := by
  refine ⟨rfl, ?_⟩
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hc : complexity g (List.replicate (3*g-3) 2).length = 5*g-5 := by
    unfold complexity
    simp only [List.length_replicate]
    omega
  have hprod : ((List.replicate (3*g-3) 2).map (fun k => (oddFactorial k : ℝ))).prod =
      (15 : ℝ)^(3*g-3) := by
    simp only [List.map_replicate, List.prod_replicate]
    norm_num [oddFactorial]
  have h3 : ((3*g-3 : ℕ) : ℝ) = 3*(g : ℝ)-3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 3*g)]
    push_cast
    ring
  have h5 : ((5*g-5 : ℕ) : ℝ) = 5*(g : ℝ)-5 := by
    rw [Nat.cast_sub (by omega : 5 ≤ 5*g)]
    push_cast
    ring
  have h53 : ((5*g-3 : ℕ) : ℝ) = 5*(g : ℝ)-3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 5*g)]
    push_cast
    ring
  have hGamma3 : Real.Gamma (3*(g : ℝ)-2) = ((3*g-3).factorial : ℝ) := by
    rw [←Real.Gamma_nat_eq_factorial]
    congr 1
    rw [h3]
    ring
  have hν : 0 < 2*(g : ℝ)-1/2 := by linarith
  have hΓν : Real.Gamma (2*(g : ℝ)-1/2) ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  have hΓ5 : Real.Gamma (5*(g : ℝ)-5) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith : 0 < 5*(g : ℝ)-5)).ne'
  have hS : External.stokesAmplitude ≠ 0 := by
    unfold External.stokesAmplitude
    exact (div_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _)
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))).ne'
  have hA : 0 < External.painleveAction := by unfold External.painleveAction; positivity
  have hpowA : Real.rpow External.painleveAction (2*(g : ℝ)-1/2) ≠ 0 :=
    (Real.rpow_pos_of_pos hA _).ne'
  have h2 : (2 : ℝ)^(2*g) = 2^g*2^g := by rw [two_mul, pow_add]
  rw [pureC, hprod, hc, External.itzykson_zuber P g hg, External.phiCoefficient,
    External.normalizedZeroInstanton, actualPureXi, hGamma3, h2, h5, h53]
  simp only [Real.rpow_eq_pow] at hpowA ⊢
  field_simp [hS, hΓν, hΓ5, hpowA,
    (show 5*(g : ℝ)-5 ≠ 0 by linarith), (show 5*(g : ℝ)-3 ≠ 0 by linarith)]
  ring_nf at hΓν hΓ5 ⊢
  field_simp [hΓν, hΓ5, (show (g : ℝ)-1 ≠ 0 by linarith)]
  ring_nf
  simp only [mul_assoc, mul_inv_cancel₀ hΓν, mul_one]

end WP.HigherOrder.V5
