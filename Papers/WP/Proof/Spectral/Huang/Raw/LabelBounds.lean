import Papers.WP.Proof.Spectral.Huang.Raw.CarrierEuler
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.Option

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP Finset

lemma multinomial_le_card_pow {ι : Type*} [Fintype ι] (f : ι → ℕ) (n : ℕ)
    (hs : ∑ i, f i = n) : Nat.multinomial univ f ≤ (Fintype.card ι)^n := by
  classical
  have hm : f ∈ piAntidiag (univ : Finset ι) n := mem_piAntidiag.mpr ⟨hs,by simp⟩
  have hh := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset ι) (fun _ => (1:ℕ)) n
  simp only [one_pow,prod_const_one,mul_one,sum_const,card_univ,smul_eq_mul,mul_one] at hh
  have hl := single_le_sum (fun g _ => Nat.zero_le (Nat.multinomial univ g)) hm
  exact hl.trans_eq hh.symm

lemma factorial_quotient_eq_multinomial {ι : Type*} [Fintype ι] (f : ι → ℕ) (n : ℕ)
    (hs : ∑i,f i=n) : (n.factorial:ℝ)/(∏i,(f i).factorial:ℝ) = Nat.multinomial univ f := by
  have hp : 0 < (∏i,(f i).factorial:ℝ) := prod_pos (fun i _ => by positivity)
  apply (div_eq_iff hp.ne').mpr
  have h := Nat.multinomial_spec univ f
  rw [hs] at h
  exact_mod_cast h.symm.trans (Nat.mul_comm _ _)

lemma carrier_multinomial_deep {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) :
    (n.factorial:ℝ)/((a₀.factorial:ℝ)*∏C:p.Block,(q.cusps C).factorial) ≤
      (p.blocks.card+1:ℝ)^n := by
  let f : Option p.Block → ℕ := fun o => o.elim a₀ q.cusps
  have hs : (∑i:Option p.Block,f i)=n := by
    have h := q.property.1
    change (∑C:p.Block,q.cusps C)+a₀=n at h
    simpa only [Fintype.sum_option,f,Option.elim_none,Option.elim_some,add_comm] using h
  have h := multinomial_le_card_pow f n hs
  have hc : (Nat.multinomial univ f:ℝ) ≤ (Fintype.card (Option p.Block):ℝ)^n := by exact_mod_cast h
  rw [←factorial_quotient_eq_multinomial f n hs] at hc
  simpa only [Fintype.prod_option,f,Option.elim_none,Option.elim_some,
    Fintype.card_option,Fintype.card_coe,Nat.cast_add,Nat.cast_one,Nat.cast_prod] using hc

lemma factorial_ratio_le_power (n a : ℕ) (ha : a ≤ n) :
    (n.factorial:ℝ)/(a.factorial:ℝ) ≤ (n+1:ℝ)^(n-a) := by
  have h := Nat.factorial_mul_descFactorial (Nat.sub_le n a)
  rw [show n-(n-a)=a by omega] at h
  have he : (n.factorial:ℝ)/(a.factorial:ℝ) = (n.descFactorial (n-a):ℝ) := by
    apply (div_eq_iff (by positivity : (a.factorial:ℝ) ≠ 0)).mpr
    exact_mod_cast h.symm.trans (Nat.mul_comm _ _)
  rw [he]
  have hh : (n.descFactorial (n-a):ℝ) ≤ (n:ℝ)^(n-a) := by
    exact_mod_cast Nat.descFactorial_le_pow n (n-a)
  exact hh.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _)

/-- Any distinguished component's cusp factorial yields the outside-cusp power;
the following deficit bookkeeping will bound its exponent by d+1. -/
lemma carrier_multinomial_outside {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (C : p.Block) :
    (n.factorial:ℝ)/((a₀.factorial:ℝ)*∏B:p.Block,(q.cusps B).factorial) ≤
      (n+1:ℝ)^(n-q.cusps C) := by
  have hp (B : p.Block) : (1:ℝ) ≤ (q.cusps B).factorial := by
    exact_mod_cast Nat.factorial_pos (q.cusps B)
  have hprod : ((q.cusps C).factorial:ℝ) ≤ ∏B:p.Block,(q.cusps B).factorial := by
    simpa only [max_eq_left (hp _),Nat.cast_prod] using
      le_prod_max_one (mem_univ C) (fun B : p.Block => ((q.cusps B).factorial:ℝ))
  have ha : (1:ℝ) ≤ a₀.factorial := by exact_mod_cast Nat.factorial_pos a₀
  have hd := hprod.trans (le_mul_of_one_le_left (by positivity) ha)
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans
    (factorial_ratio_le_power n (q.cusps C) (q.cusps_le C))

end WP.V5.Spectral.RawFollowup
