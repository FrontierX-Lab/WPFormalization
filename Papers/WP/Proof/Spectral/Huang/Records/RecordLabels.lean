import Papers.WP.Proof.Spectral.Huang.Records.RetainedSums

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP WP.V5.Spectral.RawFollowup Finset
attribute [local instance] Classical.propDecidable

lemma prod_replace_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type*} [CommMonoid M] (f : ι→M) (i : ι) (z : M) (hi : f i=1) :
    (∏j:ι,if j=i then z else f j)=(∏j:ι,f j)*z := by
  classical
  have he : (∏j∈univ.erase i,if j=i then z else f j)=∏j∈univ.erase i,f j := by
    apply prod_congr rfl
    intro j hj
    rw [ite_eq_right (mem_erase.mp hj).1]
  have hs := prod_erase_mul univ (fun j => if j=i then z else f j) (mem_univ i)
  rw [he,ite_eq_left rfl] at hs
  have hf := prod_erase_mul univ f (mem_univ i)
  rw [hi,mul_one] at hf
  rw [←hf]
  exact hs.symm

lemma reconstructed_cusp_factorials {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (g n : ℕ)
    (hg : c.val.shift h+2 ≤ g) (hn : c.val.outside a ≤ n) :
    (∏B:p.Block,((reconstruct c g n hg hn).cusps B).factorial) =
      (∏B:p.Block,(c.val.cusps B).factorial)*(n-c.val.outside a).factorial := by
  have hz : (c.val.cusps c.val.star).factorial=1 := by rw [c.property.2.1];rfl
  calc
    _ = ∏B:p.Block,if B=c.val.star then (n-c.val.outside a).factorial else (c.val.cusps B).factorial := by
      apply prod_congr rfl
      intro B hB
      change (reconstructedCusps c n B).factorial=_
      unfold reconstructedCusps
      split_ifs <;> rfl
    _ = _ := prod_replace_one (fun B=> (c.val.cusps B).factorial) c.val.star _ hz

/-- Exact single label allocation: the ambient n-dependence is one falling
factorial of degree Aout, with the small-component factorials left fixed. -/
theorem reconstructed_label_factor {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (g n : ℕ)
    (hg : c.val.shift h+2 ≤ g) (hn : c.val.outside a ≤ n) :
    (n.factorial:ℝ)/((a.factorial:ℝ)*∏B:p.Block,(((reconstruct c g n hg hn).cusps B).factorial:ℝ)) =
      (n.descFactorial (c.val.outside a):ℝ)/((a.factorial:ℝ)*∏B:p.Block,((c.val.cusps B).factorial:ℝ)) := by
  have hp : (∏B:p.Block,(((reconstruct c g n hg hn).cusps B).factorial:ℝ)) =
      (∏B:p.Block,((c.val.cusps B).factorial:ℝ))*((n-c.val.outside a).factorial:ℝ) := by
    exact_mod_cast reconstructed_cusp_factorials c g n hg hn
  have hf : ((n-c.val.outside a).factorial:ℝ)*(n.descFactorial (c.val.outside a):ℝ)=(n.factorial:ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hn
  have ha0 : (a.factorial:ℝ)≠0 := by positivity
  have hn0 : ((n-c.val.outside a).factorial:ℝ)≠0 := by positivity
  have hp0 : (∏B:p.Block,((c.val.cusps B).factorial:ℝ))≠0 := by
    apply prod_ne_zero_iff.mpr
    intro B hB
    positivity
  rw [hp,←hf]
  field_simp

/-- Unavailable labels vanish as a falling factorial before any geometric
volume is evaluated; they cannot create an invalid big cusp count. -/
lemma unavailable_label_zero {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (n : ℕ) (hn : n<c.val.outside a) :
    (n.descFactorial (c.val.outside a):ℝ)=0 := by
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hn]
  exact Nat.cast_zero

end WP.V5.Spectral.RetainedProof
