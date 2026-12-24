import Papers.WP.Proof.Weighted.V5Foundations.SharpLabelGenerating
/-! The complete printed H36 label entropy statement, including k=0. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsLabelEntropyProof
theorem active_label_entropy_sqrt_proved :
    ∃ C : ℝ, 0 < C ∧ ∀ I R N k s : ℕ, 2*k ≤ N →
      I+R ≤ N → 3*R ≤ 2*N → s ≤ k →
      let ξ := (k:ℝ)/(N-k:ℕ)
      weightedLabelSum I R s/(N.choose k:ℝ) ≤
        C*Real.sqrt ((k:ℝ)+1)*ξ^(k-s)*Real.rpow (1+ξ) (-(N:ℝ)/6) ∧
      C*Real.sqrt ((k:ℝ)+1)*ξ^(k-s)*Real.rpow (1+ξ) (-(N:ℝ)/6) ≤
        C*Real.sqrt ((k:ℝ)+1)*Real.exp (-(k:ℝ)/6) := by
  refine ⟨Real.exp 3,Real.exp_pos _,?_⟩
  intro I R N k s hN hIR hR hs
  dsimp only
  by_cases hk : k=0
  · subst k
    have hs0 : s=0 := by omega
    subst s
    norm_num [weightedLabelSum]
  · refine ⟨label_entropy_sharp_positive I R N k s (by omega) hN hIR hR hs,?_⟩
    exact label_entropy_sharp_damping (Real.exp 3) (Real.exp_pos _).le N k s (by omega) hN hs

end WP.V5.FoundationsLabelEntropyProof
