import Papers.WP.Proof.HigherOrder.V5GaussianJetPolynomial
noncomputable section
namespace WP.HigherOrder.V5
open Set

lemma real_polynomial_cube_bound {ι:Type*} (F:MvPolynomial ι ℝ) (B:ℝ) :
    ∃ C:ℝ, 0 < C ∧ ∀ v:ι→ℝ, (∀ i, |v i| ≤ B) → |MvPolynomial.eval v F| ≤ C := by
  let K:Set (ι→ℝ) := Set.pi Set.univ (fun _ => Icc (-B) B)
  have hK:IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (MvPolynomial.continuous_eval F).continuousOn
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro v hv
  have hvK:v∈K := by intro i _;exact abs_le.mp (hv i)
  exact (show |MvPolynomial.eval v F| ≤ C by simpa only [Real.norm_eq_abs] using hC v hvK).trans (le_max_right _ _)

lemma gaussian_jet_fixed_order_bound (N q:ℕ) (B:ℝ) :
    ∃ C:ℝ, 0 < C ∧ ∀ a b:ℕ→ℝ,
      (∀ n ≤ N, |a n| ≤ B ∧ |b n| ≤ B) →
      |shiftedGaussianR q (∑ j∈Finset.range (N+1),Polynomial.C ((j.factorial:ℝ)⁻¹)*
        PowerSeries.coeff N ((PowerSeries.mk (twoMonomialLog a b))^j))| ≤ C := by
  obtain ⟨C,hC,hbound⟩ := real_polynomial_cube_bound (gaussianJetPolynomial N q) B
  refine ⟨C,hC,?_⟩
  intro a b hab
  rw [←gaussianJetPolynomial_eval]
  apply hbound
  intro i
  dsimp only [gaussianJetValues]
  split_ifs
  · exact (hab i.1.val (by have hh:=i.1.isLt;omega)).2
  · exact (hab i.1.val (by have hh:=i.1.isLt;omega)).1
end WP.HigherOrder.V5
