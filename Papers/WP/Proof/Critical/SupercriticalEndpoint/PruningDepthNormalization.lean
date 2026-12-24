import Papers.WP.Proof.Spectral.Supercritical.NestedPlanar.Coefficients
import Papers.WP.Proof.Volumes.FixedGenusNormalization

/-! Exact normalization of the zero-boundary prefactor for a pruning ancestry chain.

Checkpoint reconstruction. Public declaration types were compared with the
original Lean artifacts. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open WP WP.V5.DenseGeometry
open scoped BigOperators

/-- Sum the planar annulus exponents and combine them with the terminal cap
exponent and the original root coefficient ratio. -/
theorem qAncestry_prefactor_normalization
    (P : PsiTheory) (g n s : ℕ) (a : Fin s → ℕ) (c : ℕ)
    (hg : 2 ≤ g) (ha : ∀ i, 1 ≤ a i) (hc : 2 ≤ c) (hK : (∑ i, a i) + c ≤ n) :
    let K := (∑ i, a i) + c
    (n.choose K : ℝ) * (K.factorial : ℝ) *
        (∏ i, volumeModel P 0 (a i + 2) / ((a i).factorial : ℝ)) *
        (volumeModel P 0 (c + 1) / (c.factorial : ℝ)) *
        volumeModel P g (n - K + 1) / volumeModel P g n =
      (n : ℝ) / physicalP ^ (s + 1) *
        (∏ i, realCoeff (iteratedDeriv 2 (Phi P 0)) (a i)) *
        realCoeff (iteratedDeriv 1 (Phi P 0)) c *
        (realCoeff (iteratedDeriv 1 (Phi P g)) (n - K) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1)) := by
  let K := (∑ i, a i) + c
  let j := ∑ i, (a i - 1)
  let ρ := realCoeff (iteratedDeriv 1 (Phi P g)) (n - K) /
    realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1)
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hK₂ : 2 ≤ K := hc.trans (Nat.le_add_left c (∑ i, a i))
  have hsum : (∑ i, a i) = j + s := by
    calc
      _ = ∑ i, ((a i - 1) + 1) :=
        Finset.sum_congr rfl (fun i _ => (Nat.sub_add_cancel (ha i)).symm)
      _ = _ := by simp [Finset.sum_add_distrib, j]
  have hpow : j + (c - 2) + (s + 1) = K - 1 := by dsimp [K]; omega
  have hroot := WP.V5.Stage1.NestedPlanar.root_coefficient_identity P g n K hg hK₂ hK
  have hann (i : Fin s) :
      volumeModel P 0 (a i + 2) / ((a i).factorial : ℝ) =
        realCoeff (iteratedDeriv 2 (Phi P 0)) (a i) * physicalP ^ (a i - 1) := by
    rw [WP.FixedGenus.derivative_coefficient_volume]
    have hdim : dimension 0 (a i + 2) = a i - 1 := by unfold dimension; omega
    rw [hdim]
    unfold physicalP at hP ⊢
    field_simp [hP.ne']
  have hcap :
      volumeModel P 0 (c + 1) / (c.factorial : ℝ) =
        realCoeff (iteratedDeriv 1 (Phi P 0)) c * physicalP ^ (c - 2) := by
    rw [WP.FixedGenus.derivative_coefficient_volume]
    have hdim : dimension 0 (c + 1) = c - 2 := by unfold dimension; omega
    rw [hdim]
    unfold physicalP at hP ⊢
    field_simp [hP.ne']
  have hprod :
      (∏ i, volumeModel P 0 (a i + 2) / ((a i).factorial : ℝ)) =
        (∏ i, realCoeff (iteratedDeriv 2 (Phi P 0)) (a i)) * physicalP ^ j := by
    simp only [hann, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, j]
  change (n.choose K : ℝ) * (K.factorial : ℝ) *
        (∏ i, volumeModel P 0 (a i + 2) / ((a i).factorial : ℝ)) *
        (volumeModel P 0 (c + 1) / (c.factorial : ℝ)) *
        volumeModel P g (n - K + 1) / volumeModel P g n =
      (n : ℝ) / physicalP ^ (s + 1) *
        (∏ i, realCoeff (iteratedDeriv 2 (Phi P 0)) (a i)) *
        realCoeff (iteratedDeriv 1 (Phi P 0)) c * ρ
  rw [hprod, hcap]
  calc
    _ = ((n.choose K : ℝ) * volumeModel P g (n - K + 1) / volumeModel P g n) *
          (K.factorial : ℝ) *
          ((∏ i, realCoeff (iteratedDeriv 2 (Phi P 0)) (a i)) * physicalP ^ j) *
          (realCoeff (iteratedDeriv 1 (Phi P 0)) c * physicalP ^ (c - 2)) := by ring
    _ = _ := by
      rw [hroot, ← hpow, pow_add, pow_add]
      change (n : ℝ) / ((K.factorial : ℝ) * (physicalP ^ j * physicalP ^ (c - 2) *
          physicalP ^ (s + 1))) * ρ * (K.factorial : ℝ) *
          ((∏ i, realCoeff (iteratedDeriv 2 (Phi P 0)) (a i)) * physicalP ^ j) *
          (realCoeff (iteratedDeriv 1 (Phi P 0)) c * physicalP ^ (c - 2)) = _
      field_simp [hP.ne']

end WP.V5.EndpointCuts
