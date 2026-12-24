import Papers.WP.Proof.Spectral.Huang.Scalar.LiteralNearRatio
import Papers.WP.Proof.Spectral.Huang.Scalar.RawNearSeries

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.LiteralSkeletonProof
open WP.V5.Spectral WP.V5.Spectral.RawFollowup Finset

/-- The literal finite near series, derived from the exact exp(2)/63 ratio.
The empty interval D>J is included by the finite-series lemma. -/
theorem exact_near_scalar_series (g n m R J b : ℕ) (hg : 3 ≤ g) (hm : 1 ≤ m)
    (hb : b ≤ m+2) (hd : RawTailDomain g n m R J) :
    let D := max m (R+1)
    (∑ d ∈ Icc D J, (n+1:ℝ)^(d+1)*(d+3:ℝ)^(2*b)/
      (Nat.choose (ambientFactorialIndex g n) d:ℝ)) ≤
      2*(D+3:ℝ)^(2*b)*(D.factorial:ℝ)/(g:ℝ)^D*(n+1:ℝ)^(D+1) := by
  let D := max m (R+1)
  let N := ambientFactorialIndex g n
  let x : ℕ → ℝ := fun d => (n+1:ℝ)^(d+1)*(d+3:ℝ)^(2*b)/(N.choose d:ℝ)
  have hseries : (∑ d ∈ Icc D J, x d) ≤ 2*x D := by
    apply finite_half_interval x D J (fun d => by dsimp [x];positivity)
    intro d hDd hdJ
    have hr := literal_near_ratio_source_domain g n m R J b d hb hd hDd hdJ
    have hdN : d ≤ N := by
      have hj := hd.2.2.2.2.2.2.1
      omega
    have hc : 0 < (N.choose d:ℝ) := by exact_mod_cast Nat.choose_pos hdN
    have hx : 0 < x d := by dsimp [x];positivity
    have hratio : x (d+1)/x d ≤ 1/2 := by
      apply le_trans _ hr.2.le
      convert hr.1 using 1
      simp only [x,N,Nat.cast_add,Nat.cast_one]
      ring
    have hstep := (div_le_iff₀ hx).mp hratio
    convert hstep using 1
    ring
  have hD : g+D ≤ N+1 := hd.2.2.2.1
  have hchoose := near_initial_choose g N D (by omega) hD
  have hgp : 0 < (g:ℝ)^D := pow_pos (by exact_mod_cast (show 0<g by omega)) D
  have hinit : x D ≤ (D+3:ℝ)^(2*b)*(D.factorial:ℝ)/(g:ℝ)^D*(n+1:ℝ)^(D+1) := by
    have ht := div_le_div_of_nonneg_left
      (show 0 ≤ (n+1:ℝ)^(D+1)*(D+3:ℝ)^(2*b) by positivity)
      (div_pos hgp (by positivity : (0:ℝ)<D.factorial)) hchoose
    apply ht.trans_eq
    field_simp
  exact hseries.trans (by
    convert mul_le_mul_of_nonneg_left hinit (by norm_num : (0:ℝ)≤2) using 1
    ring)

end WP.V5.Spectral.LiteralSkeletonProof
