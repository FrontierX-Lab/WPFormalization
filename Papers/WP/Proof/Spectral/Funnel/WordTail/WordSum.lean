import Papers.WP.Proof.Spectral.Funnel.WordTail.IntegerMass

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FunnelWordTail
open Real Finset WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWordProof
local instance wordPropDecidable : (p:Prop) → Decidable p := Classical.propDecidable

abbrev BlockCode (q : ℕ) := (Fin q→ℤ)×(Fin q→ℤ)
def admissibleBlockCode {q : ℕ} (p : BlockCode q) : Prop :=
  (∀i,p.1 i≠0) ∧ (∀i,p.2 i≠0)
def blockCodePowerWeight (z : ℝ) {q : ℕ} (p : BlockCode q) : ℝ :=
  blockPowerWeight z p.1*blockPowerWeight z p.2
/-- ALL actual alternating matrix words, including powers and cyclic
rotations. Invalid zero-power slots are excluded, exactly as in the source. -/
def blockWordWeight (z s : ℝ) (q : ℕ) (p : BlockCode q) : ℝ :=
  if admissibleBlockCode p then
    exp (-z*hyperbolicTranslationLength (alternatingWord s p.1 p.2)) else 0

def wordRatio (z s : ℝ) : ℝ := (integerPowerMass z)^2*exp (-z*s)

lemma block_code_power_nonneg (z : ℝ) {q : ℕ} (p : BlockCode q) :
    0 ≤ blockCodePowerWeight z p :=
  mul_nonneg (block_power_weight_nonneg z _) (block_power_weight_nonneg z _)

lemma block_code_power_mass {z : ℝ} (hz : 1/2<z) (q : ℕ) :
    Summable (fun p:BlockCode q=>blockCodePowerWeight z p) ∧
      (∑'p:BlockCode q,blockCodePowerWeight z p)=(integerPowerMass z)^(2*q) := by
  have h := integer_block_mass hz q
  have hs := h.1.mul_of_nonneg h.1 (fun m=>block_power_weight_nonneg z m)
    (fun m=>block_power_weight_nonneg z m)
  refine ⟨hs,?_⟩
  change (∑'p:(Fin q→ℤ)×(Fin q→ℤ),blockPowerWeight z p.1*blockPowerWeight z p.2)=_
  rw [←h.1.tsum_mul_tsum h.1 hs,h.2,←pow_add]
  congr 1
  omega

lemma block_word_weight_nonneg (z s : ℝ) (q : ℕ) (p : BlockCode q) :
    0 ≤ blockWordWeight z s q p := by
  unfold blockWordWeight
  split_ifs
  · exact (exp_pos _).le
  · exact le_rfl

lemma block_word_weight_le {z s : ℝ} (hz : 0 < z) (hs : 0 < s)
    (q : ℕ) (hq : 1≤q) (p : BlockCode q) :
    blockWordWeight z s q p ≤ (exp (-z*s))^q*blockCodePowerWeight z p := by
  unfold blockWordWeight
  split_ifs with h
  · have hb := actual_word_weight_bound z s hz hs q hq p.1 p.2 h.1 h.2
    simpa only [blockCodePowerWeight,blockPowerWeight,integerPowerWeight,
      Finset.prod_mul_distrib,mul_assoc] using hb
  · exact mul_nonneg (pow_nonneg (exp_pos _).le _ ) (block_code_power_nonneg z p)

/-- Genuine ALL-integer actual matrix-word envelope, retaining the exact
q and both signs of every power. It is a word sum, not a primitive-class
bijection or a hypothesis asserting the desired orbital tail. -/
theorem actual_block_word_mass {z s : ℝ} (hz : 1/2<z) (hs : 0 < s)
    (q : ℕ) (hq : 1≤q) :
    Summable (fun p:BlockCode q=>blockWordWeight z s q p) ∧
      (∑'p:BlockCode q,blockWordWeight z s q p)≤(wordRatio z s)^q := by
  have hp := block_code_power_mass hz q
  have hM := hp.1.mul_left ((exp (-z*s))^q)
  have hb (p:BlockCode q) : blockWordWeight z s q p ≤
      (exp (-z*s))^q*blockCodePowerWeight z p :=
    block_word_weight_le (by linarith) hs q hq p
  have hW := hM.of_nonneg_of_le (block_word_weight_nonneg z s q) hb
  refine ⟨hW,?_⟩
  calc
    _ ≤ ∑'p:BlockCode q,(exp (-z*s))^q*blockCodePowerWeight z p :=
      hW.tsum_le_tsum hb hM
    _ = (exp (-z*s))^q*(integerPowerMass z)^(2*q) := by
      rw [hp.1.tsum_mul_left,hp.2]
    _ = (wordRatio z s)^q := by
      unfold wordRatio
      rw [mul_pow,←pow_mul]
      ring

lemma nonzero_integer_abs_ge_one {m : ℤ} (hm : m≠0) : 1≤|(m:ℝ)| := by
  have hi : (1:ℤ)≤|m| := by have h := abs_pos.mpr hm;omega
  exact_mod_cast hi

/-- Every genuine coded word has length at least its block count times s. -/
lemma actual_word_length_ge_blocks (s : ℝ) (hs : 0 < s) (q : ℕ) (hq : 1≤q)
    (m n : Fin q→ℤ) (hm : ∀i,m i≠0) (hn : ∀i,n i≠0) :
    (q:ℝ)*s ≤ hyperbolicTranslationLength (alternatingWord s m n) := by
  have hp (i:Fin q) : 1≤|(m i:ℝ)*(n i:ℝ)| := by
    rw [abs_mul]
    have h1 := nonzero_integer_abs_ge_one (hm i)
    have h2 := nonzero_integer_abs_ge_one (hn i)
    nlinarith
  have hl : 0 ≤ ∑i:Fin q,log |(m i:ℝ)*(n i:ℝ)| :=
    Finset.sum_nonneg (fun i _=>Real.log_nonneg (hp i))
  have hw := funnel_word_proved s hs q hq m n hm hn
  linarith
end WP.V5.Spectral.FunnelWordTail
