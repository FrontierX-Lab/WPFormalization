import Papers.WP.Proof.Spectral.Huang.Raw.CarrierNearSum
import Papers.WP.Proof.Spectral.Huang.Raw.CarrierDeepSum
import Papers.WP.Proof.Spectral.Huang.Scalar.RawNearSeries
import Papers.WP.Proof.Spectral.Huang.Scalar.RawScalarBudgets

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP WP.External Finset

theorem pattern_near_raw_large_genus (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℕ, 4 ≤ C ∧ ∃ g₀ : ℕ, 3 ≤ g₀ ∧
      ∀ g ≥ g₀, ∀ n h₀ a₀ k R J : ℕ, 3 ≤ 2*h₀+a₀+k →
      RawTailDomain g n (carrierComplexity h₀ a₀ k) R J →
      ∀ p : CarrierPattern k, ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      patternNearTail G p g n h₀ a₀ R J ≤
        Θ*((C*carrierOrder h₀ a₀ k R:ℕ):ℝ)^(8*carrierOrder h₀ a₀ k R)/
          (g:ℝ)^(R+1)*(n+1:ℝ)^(R+2) := by
  obtain ⟨B,κ,hB,hκ,g₀,hg₀,h⟩ := pattern_near_scalar_domination P G
  obtain ⟨C₀,hC₀⟩ := exists_nat_gt B
  let C := max 4 C₀
  have hC : 4 ≤ C := le_max_left _ _
  have hBC : B ≤ (C:ℝ) := hC₀.le.trans (by exact_mod_cast (le_max_right 4 C₀))
  refine ⟨κ,hκ,C,hC,g₀,hg₀,?_⟩
  intro g hg n h₀ a₀ k R J hst hd p Θ hΘ hΘinv
  let m := carrierComplexity h₀ a₀ k
  let t := R+m+1
  let D := max m (R+1)
  let A : ℝ := ((C*t:ℕ):ℝ)
  have hg3 : 3 ≤ g := hg₀.trans hg
  have hm : 1 ≤ m := by dsimp [m,carrierComplexity]; omega
  have hb : p.blocks.card ≤ m+2 := by
    have hh := RawUpper.pattern_blocks_card_le p
    dsimp [m,carrierComplexity]
    omega
  have hng : n+1 ≤ g := by
    have hp : n+1 ≤ 128*(R+m+1)*(n+1) := Nat.le_mul_of_pos_left _ (by omega)
    exact hp.trans hd.1
  have hs := raw_near_scalar_series g n m R J p.blocks.card hg3 hm hb hd
  have hpref := carrier_volume_prefactor_budget B C m R p.blocks.card hB hC hBC hm hb
  have hrec := carrier_near_record_budget C m R p.blocks.card hC hm hb
  have hscale := cusp_genus_scale_mono g n D (R+1) (by omega) hng (le_max_right _ _)
  have hraw := h g hg n h₀ a₀ k R J hst hd p Θ hΘ hΘinv
  have hfactor : 0 ≤ Θ*B^(p.blocks.card+2)*((m-1).factorial:ℝ)*(p.blocks.card:ℝ) := by positivity
  calc
    _ ≤ _ := hraw
    _ ≤ (Θ*B^(p.blocks.card+2)*((m-1).factorial:ℝ)*(p.blocks.card:ℝ))*
        (2*(D+3:ℝ)^(2*p.blocks.card)*(D.factorial:ℝ)/(g:ℝ)^D*(n+1:ℝ)^(D+1)) :=
      mul_le_mul_of_nonneg_left hs hfactor
    _ = Θ*(B^(p.blocks.card+2)*((m-1).factorial:ℝ))*
        (2*(p.blocks.card:ℝ)*(D+3:ℝ)^(2*p.blocks.card)*(D.factorial:ℝ))*
          ((n+1:ℝ)^(D+1)/(g:ℝ)^D) := by ring
    _ ≤ Θ*A^(3*t)*A^(5*t)*((n+1:ℝ)^((R+1)+1)/(g:ℝ)^(R+1)) := by
      gcongr
    _ = _ := by
      rw [mul_assoc Θ (A^(3*t)) (A^(5*t)),←pow_add]
      have he : 3*t+5*t = 8*t := by omega
      rw [he]
      dsimp [A,t,m,carrierOrder]
      ring

theorem pattern_deep_raw_large_genus (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℕ, 4 ≤ C ∧ ∃ g₀ : ℕ, 3 ≤ g₀ ∧
      ∀ g ≥ g₀, ∀ n h₀ a₀ k R J : ℕ, 3 ≤ 2*h₀+a₀+k →
      RawTailDomain g n (carrierComplexity h₀ a₀ k) R J →
      ∀ p : CarrierPattern k, ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      patternDeepTail G p g n h₀ a₀ R J ≤
        Θ*((C*carrierOrder h₀ a₀ k R:ℕ):ℝ)^(3*carrierOrder h₀ a₀ k R)*
          (p.blocks.card+1:ℝ)^n*(ambientFactorialIndex g n+1:ℝ)^(2*p.blocks.card)/
            (Nat.choose (ambientFactorialIndex g n) J:ℝ) := by
  obtain ⟨B,κ,hB,hκ,g₀,hg₀,h⟩ := pattern_deep_factorial_bound P G
  obtain ⟨C₀,hC₀⟩ := exists_nat_gt B
  let C := max 4 C₀
  have hC : 4 ≤ C := le_max_left _ _
  have hBC : B ≤ (C:ℝ) := hC₀.le.trans (by exact_mod_cast (le_max_right 4 C₀))
  refine ⟨κ,hκ,C,hC,g₀,hg₀,?_⟩
  intro g hg n h₀ a₀ k R J hst hd p Θ hΘ hΘinv
  let m := carrierComplexity h₀ a₀ k
  have hm : 1 ≤ m := by dsimp [m,carrierComplexity]; omega
  have hb : p.blocks.card ≤ m+2 := by
    have hh := RawUpper.pattern_blocks_card_le p
    dsimp [m,carrierComplexity]
    omega
  have hpref := carrier_volume_prefactor_budget B C m R p.blocks.card hB hC hBC hm hb
  have hraw := h g hg n h₀ a₀ k R J hst hd.2.2.2.2.2.2.1 p Θ hΘ hΘinv
  calc
    _ ≤ _ := hraw
    _ = Θ*(B^(p.blocks.card+2)*((m-1).factorial:ℝ))*
        (p.blocks.card+1:ℝ)^n*(ambientFactorialIndex g n+1:ℝ)^(2*p.blocks.card)/
          (Nat.choose (ambientFactorialIndex g n) J:ℝ) := by ring
    _ ≤ _ := by gcongr; exact hpref

end WP.V5.Spectral.RawFollowup
