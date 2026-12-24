import Papers.WP.Proof.Spectral.Huang.Records.RecordVolumeFactorization
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangOrbitalExpansionDefinitions

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP WP.V5.Spectral.RawFollowup Finset

lemma record_complexity_le_deficit {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) :
    carrierComplexity h a k ≤ c.val.deficit h a := by
  have hd := record_deficit_add c hst
  have hb : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
  omega

lemma record_deficit_pos {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) : 1 ≤ c.val.deficit h a := by
  have hc := record_complexity_le_deficit c hst
  have hm : 1 ≤ carrierComplexity h a k := by unfold carrierComplexity;omega
  omega

lemma record_card_bound {k : ℕ} (p : CarrierPattern k) (h a R : ℕ) :
    Fintype.card (RetainedRecord p h a R) ≤ p.blocks.card*(R+3)^(2*p.blocks.card) := by
  classical
  calc
    _ ≤ Fintype.card (RetainedCode p R) := Fintype.card_subtype_le _
    _ = _ := by
      simp only [RetainedCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
      rw [←pow_add,show p.blocks.card+p.blocks.card=2*p.blocks.card by omega]

lemma record_label_bound_sharp {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (n : ℕ) :
    (n.descFactorial (c.val.outside a):ℝ)/((a.factorial:ℝ)*∏B:p.Block,((c.val.cusps B).factorial:ℝ)) ≤
      (n+1:ℝ)^(c.val.outside a) := by
  have ha : (1:ℝ) ≤ a.factorial := by exact_mod_cast Nat.factorial_pos a
  have hp : (1:ℝ) ≤ ∏B:p.Block,((c.val.cusps B).factorial:ℝ) := by
    apply one_le_prod₀
    intro B hB
    exact_mod_cast Nat.factorial_pos (c.val.cusps B)
  have hd : (1:ℝ) ≤ (a.factorial:ℝ)*∏B:p.Block,((c.val.cusps B).factorial:ℝ) := by nlinarith
  have hdp : (0:ℝ) < (a.factorial:ℝ)*∏B:p.Block,((c.val.cusps B).factorial:ℝ) := by linarith
  have hc : (n.descFactorial (c.val.outside a):ℝ) ≤ (n:ℝ)^(c.val.outside a) := by
    exact_mod_cast Nat.descFactorial_le_pow n (c.val.outside a)
  calc
    _ ≤ (n.descFactorial (c.val.outside a):ℝ) :=
      (div_le_iff₀ hdp).mpr (le_mul_of_one_le_right (Nat.cast_nonneg _) hd)
    _ ≤ (n:ℝ)^(c.val.outside a) := hc
    _ ≤ (n+1:ℝ)^(c.val.outside a) := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _

lemma record_label_bound {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) (n : ℕ) :
    (n.descFactorial (c.val.outside a):ℝ)/((a.factorial:ℝ)*∏B:p.Block,((c.val.cusps B).factorial:ℝ)) ≤
      (n+1:ℝ)^(c.val.deficit h a+1) :=
  (record_label_bound_sharp c n).trans (pow_le_pow_right₀ (by norm_num)
    (by have := record_shift_outside_budget c hst; omega))

/-- The printed weaker linear support/order domain already supplies the
ordinary g>=R+3 reconstruction budget. No quadratic cusp condition is used. -/
lemma unabsorbed_reconstruction_genus (C R n g : ℕ) (T : ℝ) (hC : 8 ≤ C)
    (hdom : ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g) : R+3 ≤ g := by
  have ho : R+1 ≤ huangOrder R T := by unfold huangOrder;omega
  have hbN : R+3 ≤ C*huangOrder R T := by nlinarith
  have hb : (R+3:ℝ) ≤ ((C*huangOrder R T:ℕ):ℝ) := by exact_mod_cast hbN
  have hbase : (1:ℝ) ≤ ((C*huangOrder R T:ℕ):ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) R]
  have hp := le_self_pow₀ hbase (show C≠0 by omega)
  have hs : (1:ℝ) ≤ n+1 := by norm_num
  have hmul := le_mul_of_one_le_right
    (pow_nonneg (Nat.cast_nonneg (C*huangOrder R T)) C) hs
  have hgR : (R+3:ℝ) ≤ g := hb.trans (hp.trans (hmul.trans hdom))
  exact_mod_cast hgR

end WP.V5.Spectral.RetainedProof
