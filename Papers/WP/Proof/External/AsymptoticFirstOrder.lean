import Papers.WP.Proof.External.Painleve
import Papers.WP.Proof.External.SpecialFunctions
import Papers.WP.Proof.Analysis.GammaFirstOrder
import Papers.WP.Proof.Analysis.PainleveFirstOrder

/-! Classical fixed first-order errors, separated from the new WP proofs.

PI-LEADING: GIKM, arXiv:1002.3634v3, PDF p.13, Eqs.(2.41)--(2.45)
prove Eq.(1.4) with an O(N^(-m-1)) error for each fixed m. At m=1,
Eq.(1.7) gives u_{1,1}*action=-1/8. In the existing real Stokes
normalization this is exactly the first estimate below. No growing-order
constant or parameter uniformity is admitted. The first correction is now
proved from the actual rational coefficient recurrence and Gamma log-convexity,
using the still-external leading Stokes estimate `painleve_leading_error`.

SF-GAMMA-RATIO: DLMF 5.11.13 and 5.11.15, fixed real shifts and x>0
tending to infinity. G_1(a,b)=(a-b)(a+b-1)/2. Constants may depend
on both shifts. The Gamma estimate is proved from the exact recurrence,
quadratic logarithm expansion and a discrete cubic-error tail bound. The
paper's endpoint matching remains a local proof.
-/
noncomputable section
namespace WP.External

@[blueprint "ext:painleve-leading"]
theorem painleve_first_correction_error :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G,
      |normalizedZeroInstanton g-(1-1/(8*(2*(g : ℝ)-3/2)))| ≤ C/(g : ℝ)^2 := by
  exact WP.Analysis.painleve_first_correction_error_of_leading painleve_leading_error

@[blueprint "ext:stirling"]
theorem gamma_ratio_first_correction_error (a b : ℝ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |Real.Gamma (x+a)/(Real.Gamma (x+b)*Real.rpow x (a-b))-
        (1+(a-b)*(a+b-1)/(2*x))| ≤ C/x^2 := by
  exact WP.Analysis.gamma_ratio_first_correction a b

end WP.External
