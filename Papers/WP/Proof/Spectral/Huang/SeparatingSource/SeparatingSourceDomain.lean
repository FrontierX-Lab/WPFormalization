import Papers.WP.Proof.Spectral.Huang.Raw.SeparatingRawComplete

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP WP.External Finset

/-- Literal separating t=r domain. No auxiliary r+1 budget is imposed. -/
def SeparatingRawDomain (g n r J : ℕ) : Prop :=
  128*r*(n+1)≤g ∧
  g≤ambientFactorialIndex g n ∧ ambientFactorialIndex g n≤3*g ∧
  g+r≤ambientFactorialIndex g n+1 ∧ r≤J ∧
  (ambientFactorialIndex g n:ℝ)/(128*(n+1:ℝ))≤J ∧
  2*J≤ambientFactorialIndex g n ∧
  J=⌊(ambientFactorialIndex g n:ℝ)/(64*(n+1:ℝ))⌋₊

lemma separatingSourceDomain_to_raw (g n r J : ℕ) (hr : 1≤r)
    (h : SeparatingRawDomain g n r J) : RawTailDomain g n 0 (r-1) J := by
  have he : r-1+1=r := by omega
  simpa only [SeparatingRawDomain,RawTailDomain,Nat.add_zero,he,max_eq_right (Nat.zero_le r)] using h

/-- The inclusive near sum needs exactly the source's r endpoint and existing
window constraints; no m=1 surrogate or 128(r+1)s budget enters. -/
theorem separating_near_scalar_source (g n r J : ℕ) (hg : 3≤g)
    (hd : SeparatingRawDomain g n r J) :
    (∑d∈Icc r J,(n+1:ℝ)^(d+1)/(Nat.choose (ambientFactorialIndex g n) d:ℝ)) ≤
      2*(r.factorial:ℝ)/(g:ℝ)^r*(n+1:ℝ)^(r+1) := by
  let N := ambientFactorialIndex g n
  let a : ℕ→ℝ := fun d => (n+1:ℝ)^(d+1)/(Nat.choose N d:ℝ)
  have hJ : (J:ℝ)≤(N:ℝ)/(64*(n+1:ℝ)) := by
    rw [hd.2.2.2.2.2.2.2]
    exact Nat.floor_le (by positivity)
  have htail : (∑d∈Icc r J,a d)≤2*a r := by
    apply finite_half_interval a r J (fun d => by dsimp [a];positivity)
    intro d hdr hdJ
    have hh := near_scalar_step N (n+1) J d 0 (by omega)
      (by simpa only [Nat.cast_add,Nat.cast_one] using hJ) hd.2.2.2.2.2.2.1 hdJ (by omega)
    simpa only [a,mul_zero,pow_zero,mul_one,Nat.cast_add,Nat.cast_one,
      show d+1+1=d+2 by omega] using hh
  have hchoose := near_initial_choose g N r (by omega) hd.2.2.2.1
  have hgp : 0<(g:ℝ)^r := pow_pos (by exact_mod_cast (show 0<g by omega)) r
  have hinit : a r≤(r.factorial:ℝ)/(g:ℝ)^r*(n+1:ℝ)^(r+1) := by
    have hh := div_le_div_of_nonneg_left (show 0≤(n+1:ℝ)^(r+1) by positivity)
      (div_pos hgp (by positivity : (0:ℝ)<r.factorial)) hchoose
    apply hh.trans_eq
    field_simp
  exact htail.trans (by convert mul_le_mul_of_nonneg_left hinit (by norm_num : (0:ℝ)≤2) using 1;ring)

end WP.V5.Spectral.RawFollowup
