import Papers.WP.Proof.Spectral.Huang.WeakNativeTrace

/-! The exact pointwise odd-cusp estimate on the given physical primitive catalogue. -/

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.AmbientSpectral
open WP.External WP.V5.Spectral WP.V5.Spectral.DetectorProof
open WP.V5.Spectral.SharpFirstMoment Set Polynomial

theorem weak_pointwise_odd_trace {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H)
    (b : HuangBump) (L B₀ : ℝ) (hL : 1 ≤ L) (hB₀ : 0 ≤ B₀)
    (ha : 1 < huangMultiplierA b)
    (hTests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) B₀) :
    ∀ (g n Q : ℕ), 3 ≤ g → Odd n → n ≤ g → 1 ≤ Q → Q^2 ≤ g →
      ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
      (∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ (Polynomial.X * p).eval x) →
      ∀ X : G.Moduli g n (fun _ => 0), ∃ r : ℝ, 0 ≤ r ∧ r ≤ 2*g + (n : ℝ) ∧
        0 ≤ (surfaceArea g n - r / truncationHeight L Q) * identityTerm b p +
          r * parabolicTerm b p L Q +
          huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*L) -
          (1 - r / (surfaceArea g n * truncationHeight L Q)) *
            (Polynomial.X*p).eval (huangMultiplierA b) := by
  intro g n Q hg hn _ hQ _ p hdeg hp X
  obtain ⟨m, _, hm, htrace⟩ :=
    weak_orbital_two_sided G H A b L B₀ hL hB₀ ha hTests g n Q hg hn hQ X
  refine ⟨m, Nat.cast_nonneg _, by exact_mod_cast hm, sub_nonneg.mpr ?_⟩
  have hA : 0 < surfaceArea g n := by
    have hg' : 3 ≤ (g : ℝ) := by exact_mod_cast hg
    exact mul_pos (by positivity) (by linarith only [hg', Nat.cast_nonneg (α := ℝ) n])
  have hY : 0 < truncationHeight L Q := by unfold truncationHeight; positivity
  apply le_trans _ ((htrace p hdeg).2 hp)
  exact le_of_eq (by field_simp)

end WP.V5.AmbientSpectral
