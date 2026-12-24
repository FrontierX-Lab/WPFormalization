import Papers.WP.Proof.Spectral.Huang.SeparatingSource.SeparatingSourceLarge
import Papers.WP.Proof.Spectral.Huang.SeparatingSource.SeparatingSourceFinite
import Papers.WP.Proof.Spectral.Huang.RawUpper.RawBinomialLower
import Papers.WP.Proof.Spectral.Huang.RawUpper.RawLogCosts

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP WP.External Real Finset

/-- The entire original ordered separating raw theorem type. No volume or
near/deep estimate remains an explicit premise of this theorem. -/
theorem huang_separating_raw_source_domain_proved {P : PsiTheory} (G : WeilPeterssonGeometry P) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ B : ℝ, 1 ≤ B ∧
      ∀ g n r J : ℕ, ∀ Θ : ℝ, 3 ≤ g → 1 ≤ r →
        SeparatingRawDomain g n r J → 1 ≤ Θ →
        Θ⁻¹ ≤ exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
        separatingNearTail G g n r J ≤
          12*B*Θ*(r.factorial:ℝ)/(g:ℝ)^r*(n+1:ℝ)^(r+1) ∧
        separatingDeepTail G g n r J ≤
          B*Θ*(g+1:ℝ)*2^n/(Nat.choose (ambientFactorialIndex g n) J:ℝ) ∧
        exp ((ambientFactorialIndex g n:ℝ)*log (64*(n+1:ℝ))/(128*(n+1:ℝ))) ≤
          (Nat.choose (ambientFactorialIndex g n) J:ℝ) ∧
        (r:ℝ)*log g+log (g+1:ℝ)+(n:ℝ)*log 2 ≤ criticalDeepExponent g (n+1) r := by
  obtain ⟨κ,hκ,B,hB,g₀,hg₀,h⟩ := separating_raw_large_genus_source P G
  obtain ⟨Bf,hBf,hfinite⟩ := RawUpper.separating_raw_upper_finite_prefix_source G g₀
  let B₀ := max B Bf
  have hBB : B ≤ B₀ := le_max_left _ _
  have hBfB : Bf ≤ B₀ := le_max_right _ _
  refine ⟨κ,hκ,B₀,hB.trans hBB,?_⟩
  intro g n r J Θ hg hr hd hΘ hΘinv
  refine ⟨?_,?_,RawUpper.raw_binomial_lower g n 0 (r-1) J (separatingSourceDomain_to_raw g n r J hr hd),
    RawUpper.raw_separating_log_cost g n r hg hr⟩
  · by_cases hlarge : g₀ ≤ g
    · have hh := (h g hlarge n r J hr hd Θ hΘ hΘinv).1
      exact hh.trans (by gcongr)
    · have hh := (hfinite g n r J Θ hg (by omega) hr hd hΘ).1
      exact hh.trans (by gcongr)
  · by_cases hlarge : g₀ ≤ g
    · have hh := (h g hlarge n r J hr hd Θ hΘ hΘinv).2
      exact hh.trans (by gcongr)
    · have hh := (hfinite g n r J Θ hg (by omega) hr hd hΘ).2
      exact hh.trans (by gcongr)

end WP.V5.Spectral.RawFollowup
