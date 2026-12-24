import Papers.WP.Proof.Spectral.Huang.RawUpper.RawTailDomainDefinitions

/-! Full-domain elementary logarithmic costs from Appendix H. -/
noncomputable section
namespace WP.V5.Spectral.RawUpper
open WP Real

lemma pattern_blocks_card_le {k : ℕ} (p : CarrierPattern k) : p.blocks.card ≤ k := by
  classical
  let f : p.Block → Fin k := fun B => Classical.choose (p.block_nonempty B)
  have hf (B : p.Block) : f B ∈ B.val := Classical.choose_spec (p.block_nonempty B)
  have hi : Function.Injective f := by
    intro B C h
    apply Subtype.ext
    by_contra hne
    have hd := p.property.2.2.2.2.1 B.val B.property C.val C.property hne
    have hC : f B ∈ C.val := by rw [h]; exact hf C
    exact Finset.disjoint_left.mp hd (hf B) hC
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hi

/-- The carrier cost inequality uses only the actual pattern geometry, not its
weight or a raw-tail estimate. -/
theorem raw_pattern_log_cost (g n h₀ a₀ k R J : ℕ) (hg : 3 ≤ g)
    (hst : 3 ≤ 2*h₀+a₀+k)
    (hd : RawTailDomain g n (carrierComplexity h₀ a₀ k) R J) (p : CarrierPattern k) :
    (R+1:ℝ)*log g+(n:ℝ)*log (p.blocks.card+1:ℝ)+
      2*(p.blocks.card:ℝ)*log (ambientFactorialIndex g n+1:ℝ) ≤
        criticalDeepExponent g (n+1) (carrierOrder h₀ a₀ k R) := by
  let t := carrierOrder h₀ a₀ k R
  let b := p.blocks.card
  have hb : b ≤ k := pattern_blocks_card_le p
  have ht : 2 ≤ t := by dsimp [t,carrierOrder,carrierComplexity]; omega
  have hk : k ≤ carrierComplexity h₀ a₀ k+2 := by unfold carrierComplexity; omega
  have hrb : R+1+2*b ≤ 4*t := by dsimp [t,carrierOrder,carrierComplexity] at *; omega
  have hb3 : 2*b ≤ 3*t := by dsimp [t,carrierOrder,carrierComplexity] at *; omega
  have hbt : b+1 ≤ 2*t := by dsimp [t,carrierOrder,carrierComplexity] at *; omega
  have hg0 : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hlg : 0 ≤ log (g:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ g by omega))
  have hl4 : 0 ≤ log (4:ℝ) := log_nonneg (by norm_num)
  have hlt : 0 ≤ log (2*(t:ℝ)) := log_nonneg (by exact_mod_cast (show 1 ≤ 2*t by omega))
  have hlb : log (b+1:ℝ) ≤ log (2*(t:ℝ)) :=
    log_le_log (by positivity) (by exact_mod_cast hbt)
  have hlN : log (ambientFactorialIndex g n+1:ℝ) ≤ log 4+log g := by
    have hN : (ambientFactorialIndex g n+1:ℝ) ≤ 4*(g:ℝ) := by
      have hh := hd.2.2.1
      exact_mod_cast (show ambientFactorialIndex g n+1 ≤ 4*g by omega)
    simpa only [log_mul (by norm_num : (4:ℝ) ≠ 0) hg0.ne'] using
      log_le_log (by positivity) hN
  change (R+1:ℝ)*log g+(n:ℝ)*log (b+1:ℝ)+
    2*(b:ℝ)*log (ambientFactorialIndex g n+1:ℝ) ≤ _
  calc
    _ ≤ (R+1:ℝ)*log g+(n:ℝ)*log (2*(t:ℝ))+2*(b:ℝ)*(log 4+log g) := by
      gcongr
    _ = ((R:ℝ)+1+2*b)*log g+(n:ℝ)*log (2*(t:ℝ))+2*(b:ℝ)*log 4 := by ring
    _ ≤ 4*(t:ℝ)*log g+(n+1:ℝ)*log (2*(t:ℝ))+3*(t:ℝ)*log 4 := by
      have h₁ := mul_le_mul_of_nonneg_right (show (R:ℝ)+1+2*b ≤ 4*t by exact_mod_cast hrb) hlg
      have h₂ := mul_le_mul_of_nonneg_right (show 2*(b:ℝ) ≤ 3*t by exact_mod_cast hb3) hl4
      linarith
    _ = _ := rfl

/-- The ordered separating cost inequality holds at every r≥1 and g≥3. -/
theorem raw_separating_log_cost (g n r : ℕ) (hg : 3 ≤ g) (hr : 1 ≤ r) :
    (r:ℝ)*log g+log (g+1:ℝ)+(n:ℝ)*log 2 ≤ criticalDeepExponent g (n+1) r := by
  have hg0 : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hlg : 0 ≤ log (g:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ g by omega))
  have hl4 : 0 ≤ log (4:ℝ) := log_nonneg (by norm_num)
  have hlr : 0 ≤ log (2*(r:ℝ)) := log_nonneg (by exact_mod_cast (show 1 ≤ 2*r by omega))
  have hl2 : log (2:ℝ) ≤ log (2*(r:ℝ)) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ 2*r by omega))
  have hlg1 : log (g+1:ℝ) ≤ log 4+log g := by
    simpa only [log_mul (by norm_num : (4:ℝ) ≠ 0) hg0.ne'] using
      log_le_log (by positivity : 0 < (g+1:ℝ))
        (show (g+1:ℝ) ≤ 4*g by
          have : (3:ℝ) ≤ g := by exact_mod_cast hg
          linarith)
  have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hm₁ := mul_le_mul_of_nonneg_right (show (r:ℝ)+1 ≤ 4*r by linarith) hlg
  have hm₂ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 3*r by linarith) hl4
  have hm₃ := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (α:=ℝ) n)
  unfold criticalDeepExponent
  nlinarith

end WP.V5.Spectral.RawUpper
