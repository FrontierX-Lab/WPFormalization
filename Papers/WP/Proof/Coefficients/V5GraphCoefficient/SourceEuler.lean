import Papers.WP.Proof.Coefficients.V5GraphCoefficient.EventualTransfer

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.GraphCoefficient
open scoped BigOperators

/-- Exactly the fixed deficit h0+k−sigma−b−c+1 in the source Euler equation.
Connectedness below guarantees that this natural subtraction is untruncated. -/
def fixedGraphGenusDeficit (h₀ k σ b c : ℕ) : ℕ :=
  h₀ + k + 1 - (σ + b + c)

lemma connected_genus_deficit_eq (h₀ k σ b c : ℕ)
    (hpair : σ ≤ k) (hconnected : b + c ≤ k - σ + 1) :
    fixedGraphGenusDeficit h₀ k σ b c + σ + b + c = h₀ + k + 1 := by
  unfold fixedGraphGenusDeficit
  omega

lemma source_euler_genus_sum {b : ℕ} (a : Fin b → ℕ) (g h₀ k σ c : ℕ)
    (hpair : σ ≤ k) (hconnected : b + c ≤ k - σ + 1)
    (heuler : ((∑ i, a i : ℕ) : ℤ) =
      (g : ℤ) - h₀ - k + σ + b + c - 1) :
    (∑ i, a i) = g - fixedGraphGenusDeficit h₀ k σ b c := by
  have hd := connected_genus_deficit_eq h₀ k σ b c hpair hconnected
  have hdZ := congrArg (fun n : ℕ => (n : ℤ)) hd
  push_cast at hdZ
  have heq : (∑ i, a i) + fixedGraphGenusDeficit h₀ k σ b c = g := by
    exact_mod_cast (show ((∑ i, a i : ℕ) : ℤ) +
      (fixedGraphGenusDeficit h₀ k σ b c : ℤ) = g by omega)
  omega

end WP.V5.Stage1.GraphCoefficient
