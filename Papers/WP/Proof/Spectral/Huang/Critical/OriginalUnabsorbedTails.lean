import Papers.WP.Proof.Spectral.Huang.Critical.CriticalTailExtension
import Papers.WP.Proof.Spectral.Huang.Envelope.HuangEnvelopeComplete
import Papers.WP.Proof.Spectral.Scalar.CriticalDeepChain

/-! The exact prefactors of (J.30)–(J.33), before the final power absorption. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral

open WP WP.External RawFollowup Finset Real

/-- The prefactor in the printed critical complementary-volume tails. -/
def criticalPatternPrefactor (M κ B : ℝ) (m b : ℕ) : ℝ :=
  exp (κ * M ^ 2 / 2) * B ^ (b+2) * sqrt b * (m-1).factorial

set_option maxHeartbeats 0 in
-- The volume envelope unfolds the original normalization and its factorial factors.
/-- The same all-genus WP envelope, including closed and terminal types,
yields the original explicit uniform exponential loss in (J.30). -/
theorem original_critical_volume_envelope_J30 {P : PsiTheory}
    (G : WeilPeterssonGeometry P) :
    ∃ U β κ : ℝ, 1 ≤ U ∧ 0 < β ∧ 0 < κ ∧
      (∀ u v : ℕ, Stable u v →
        cuspVolume G u v ≤ U * (4 * π ^ 2) ^ (ambientFactorialIndex u v) *
          (ambientFactorialIndex u v).factorial / sqrt (complexity u v)) ∧
      (∀ u v : ℕ, Stable u v → ∀ L : Fin v → ℝ, (∀ i, 0 ≤ L i) →
        wpVolume G u v L ≤ cuspVolume G u v * exp ((∑ i, L i) / 2)) ∧
      ∀ (g n : ℕ), 2 ≤ g → ∀ M : ℝ, 1 ≤ M → (n+1 : ℝ) ≤ M * sqrt g →
        let v := β * (4 * π ^ 2) ^ (ambientFactorialIndex g n) *
          (ambientFactorialIndex g n).factorial / sqrt g
        exp (-κ * M ^ 2 / 2) * v ≤
          v * exp (-κ * (n : ℝ) * (n+1 : ℝ) / (2*g)) ∧
        v * exp (-κ * (n : ℝ) * (n+1 : ℝ) / (2*g)) ≤ cuspVolume G g n := by
  obtain ⟨U,β,κ,hU,hβ,hκ,hUp,hLo,hWp⟩ := EnvelopeProof.huang_volume_envelope_complete P G
  refine ⟨U,β,κ,hU,hβ,hκ,hUp,hWp,?_⟩
  intro g n hg M hM hn
  have hw := (critical_volume_normalization κ M hκ (by linarith) (by omega : 0 < g) hn).2
  rw [← exp_neg, show -(κ * M ^ 2 / 2) = -κ * M ^ 2 / 2 by ring] at hw
  constructor
  · rw [mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  · exact hLo g hg n

set_option maxHeartbeats 0 in
-- The largest block comparison expands the dependent component and cusp counts.
/-- The largest actual complement has at least the average lower bound
stated in the proof of (J.30). The same Euler sum keeps all stable types. -/
theorem original_critical_largest_complement {g n h₀ a₀ k R J : ℕ}
    {p : CarrierPattern k} (q : ComplementaryAllocation p g n h₀ a₀)
    (hst : 3 ≤ 2 * h₀ + a₀ + k) (hd : RawTailDomain g n (carrierComplexity h₀ a₀ k) R J) :
    (g : ℝ) / p.blocks.card ≤
      complexity (q.genus (largestBlock q))
        (q.cusps (largestBlock q)+(largestBlock q).val.card) := by
  let c (B : p.Block) := complexity (q.genus B) (q.cusps B+B.val.card)
  have hc (B : p.Block) : c B = q.factorialIndex B+1 := by
    have h := q.property.2.2 B
    change 3 ≤ 2*q.genus B+q.cusps B+B.val.card at h
    unfold c complexity ComplementaryAllocation.factorialIndex
    omega
  have hsum : g ≤ ∑ B : p.Block, c B := by
    have h := carrier_complexity_budget q hst
    have hD := hd.2.2.2.1
    have hm : carrierComplexity h₀ a₀ k ≤ max (carrierComplexity h₀ a₀ k) (R+1) := le_max_left _ _
    change carrierComplexity h₀ a₀ k + (∑ B : p.Block, c B) = 2*g+n-2 at h
    unfold ambientFactorialIndex at hD
    omega
  have hle (B : p.Block) : c B ≤ c (largestBlock q) := by
    rw [hc, hc, ← largestBlock_sup q]
    exact Nat.add_le_add_right (Finset.le_sup (f := q.factorialIndex) (mem_univ B)) _
  have hb : 0 < p.blocks.card := p.blocks_nonempty.card_pos
  apply (div_le_iff₀ (by exact_mod_cast hb)).2
  have hs : g ≤ p.blocks.card * c (largestBlock q) := hsum.trans (by
    simpa only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] using
      (sum_le_sum (s := (univ : Finset p.Block)) (fun B _ => hle B)))
  rw [mul_comm]
  exact_mod_cast hs

set_option maxHeartbeats 0 in
-- The two tails retain every original genus and length-dependent factor.
/-- The actual near and deep complementary sums have the precise source
prefactor and exponents in (J.31) and (J.32), prior to power absorption. -/
theorem original_critical_pattern_tails_J31_J32 {P : PsiTheory} (G : WeilPeterssonGeometry P) :
    ∃ B κ : ℝ, 2 ≤ B ∧ 0 < κ ∧ ∃ g₀ : ℕ, 3 ≤ g₀ ∧
      ∀ g ≥ g₀, ∀ (n h₀ a₀ k R J : ℕ), 3 ≤ 2*h₀+a₀+k →
      RawTailDomain g n (carrierComplexity h₀ a₀ k) R J →
      ∀ (M : ℝ), 1 ≤ M → (n+1 : ℝ) ≤ M * sqrt g → ∀ p : CarrierPattern k,
        let m := carrierComplexity h₀ a₀ k
        let r := R+1
        let D := max m r
        let b := p.blocks.card
        let N := ambientFactorialIndex g n
        let A := criticalPatternPrefactor M κ B m b
        let F := 2*A*(b:ℝ)*(D+3:ℝ)^(2*b)*(D.factorial:ℝ)
        patternNearTail G p g n h₀ a₀ R J ≤ F*((n+1:ℝ)^(D+1)/(g:ℝ)^D) ∧
        F*((n+1:ℝ)^(D+1)/(g:ℝ)^D) ≤ F*((n+1:ℝ)^(r+1)/(g:ℝ)^r) ∧
        (b = 1 → patternDeepTail G p g n h₀ a₀ R J = 0) ∧
        patternDeepTail G p g n h₀ a₀ R J ≤
          A*(b+1:ℝ)^n*(N+1:ℝ)^(2*b)*exp (-(N:ℝ)*log (64*(n+1:ℝ))/(128*(n+1:ℝ))) := by
  obtain ⟨B₁,κ₁,hB₁,hκ₁,g₁,hg₁,hNear⟩ := pattern_near_scalar_domination P G
  obtain ⟨B₂,κ₂,hB₂,_hκ₂,g₂,hg₂,hDeep⟩ := pattern_deep_factorial_bound P G
  let B := max B₁ B₂
  let κ := max κ₁ κ₂
  refine ⟨B,κ,hB₁.trans (le_max_left _ _),hκ₁.trans_le (le_max_left _ _),
    max g₁ g₂,hg₁.trans (le_max_left _ _),?_⟩
  intro g hg n h₀ a₀ k R J hst hd M hM hn p
  let m := carrierComplexity h₀ a₀ k
  let r := R+1
  let D := max m r
  let b := p.blocks.card
  let N := ambientFactorialIndex g n
  let Θ := exp (κ*M^2/2)
  let A := criticalPatternPrefactor M κ B m b
  let F := 2*A*(b:ℝ)*(D+3:ℝ)^(2*b)*(D.factorial:ℝ)
  have h₁ : g₁ ≤ g := (le_max_left _ _).trans hg
  have h₂ : g₂ ≤ g := (le_max_right _ _).trans hg
  have hg₃ : 3 ≤ g := hg₁.trans h₁
  have hm : 1 ≤ m := by unfold m carrierComplexity; omega
  have hb : b ≤ m+2 := by
    have hh := RawUpper.pattern_blocks_card_le p; unfold m carrierComplexity b; omega
  have hb₁ : 1 ≤ b := p.blocks_nonempty.card_pos
  have hroot : (1 : ℝ) ≤ sqrt (b:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hb₁)
  have hgpos : 0<g := by omega
  obtain ⟨hΘ,hΘinv⟩ := critical_volume_normalization κ M (hκ₁.trans_le (le_max_left _ _))
    (by linarith) hgpos hn
  have hBase (B' : ℝ) (hB' : 0 ≤ B') (hB'B : B' ≤ B) : Θ*B'^(b+2)*(m-1).factorial ≤ A := by
    calc
      _ ≤ Θ*B^(b+2)*(m-1).factorial := by gcongr
      _ ≤ A := by
        change Θ*B^(b+2)*(m-1).factorial ≤ Θ*B^(b+2)*sqrt (b:ℝ)*(m-1).factorial
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hroot)
          (by positivity)
  have hAn := hBase B₁ (by linarith) (le_max_left _ _)
  have hAd := hBase B₂ (by linarith) (le_max_right _ _)
  have hA : 0 ≤ A := by unfold A criticalPatternPrefactor; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hNear₀ := hNear g h₁ n h₀ a₀ k R J hst hd p Θ hΘ
    (retained_theta_mono κ₁ κ (le_max_left _ _) g n hgpos Θ hΘinv)
  have hDeep₀ := hDeep g h₂ n h₀ a₀ k R J hst hd.2.2.2.2.2.2.1 p Θ hΘ
    (retained_theta_mono κ₂ κ (le_max_right _ _) g n hgpos Θ hΘinv)
  have hs := raw_near_scalar_series g n m R J b hg₃ hm hb hd
  have hchoose := RawUpper.raw_binomial_lower g n m R J hd
  have hng : n+1 ≤ g := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 128*(R+m+1))).trans hd.1
  have hD : D ≤ J := (show D ≤ R+m+1 by unfold D r; omega).trans hd.2.2.2.2.1
  refine ⟨?_,?_,?_,?_⟩
  · change patternNearTail G p g n h₀ a₀ R J ≤ F*((n+1:ℝ)^(D+1)/(g:ℝ)^D)
    calc
      _ ≤ _ := hNear₀
      _ ≤ A*(b:ℝ)*(2*(D+3:ℝ)^(2*b)*(D.factorial:ℝ)/(g:ℝ)^D*(n+1:ℝ)^(D+1)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hAn (by positivity))
          hs (by positivity) (by positivity)
      _ = _ := by dsimp [F]; ring
  · exact mul_le_mul_of_nonneg_left
      (cusp_genus_scale_mono g n D r (by omega) hng (le_max_right _ _)) hF
  · intro hSingle
    classical
    unfold patternDeepTail
    apply sum_eq_zero
    intro q _
    have hs := small_factorial_budget q (by omega : 2 ≤ g) hst
    have hCard : Fintype.card p.Block = 1 := by simpa only [Fintype.card_coe] using hSingle
    have hErase : (univ : Finset p.Block).erase (largestBlock q) = ∅ := by
      ext i
      have hi := Fintype.card_le_one_iff.mp hCard.le i (largestBlock q)
      simp [hi]
    rw [hErase,sum_empty] at hs
    have hq : q.deficit ≤ J := by change b=1 at hSingle; omega
    simp only [not_lt.mpr hq, and_false, ite_false]
  · change patternDeepTail G p g n h₀ a₀ R J ≤ A*(b+1:ℝ)^n*(N+1:ℝ)^(2*b)*_
    calc
      _ ≤ _ := hDeep₀
      _ ≤ (A*(b+1:ℝ)^n*(N+1:ℝ)^(2*b)) /
          exp ((N:ℝ)*log (64*(n+1:ℝ))/(128*(n+1:ℝ))) := by
        exact div_le_div₀ (by positivity) (by gcongr) (exp_pos _) hchoose
      _ = _ := by rw [show -(N:ℝ)*log (64*(n+1:ℝ))/(128*(n+1:ℝ)) =
          -((N:ℝ)*log (64*(n+1:ℝ))/(128*(n+1:ℝ))) by ring, exp_neg, div_eq_mul_inv]

end WP.V5.Spectral
