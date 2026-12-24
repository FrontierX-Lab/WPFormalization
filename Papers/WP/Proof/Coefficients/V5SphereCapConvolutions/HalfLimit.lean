import Papers.WP.Proof.Coefficients.V5SphereCapConvolutions.Uniform

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Filter Set
open scoped Topology BigOperators
namespace WP.V5.SphereCap
open WP.V5.Stage1.CapProductTails WP.V5.FixedGenusParent

lemma uniform_power_tail_limit_bound {α:Type*}(S:Set α)(A:ℕ→α→ℝ)(a:α→ℝ)
 (beta C:ℝ)(hA:∀n x,x∈S→0≤A n x ∧ A n x≤C*powerTail beta n)
 (hlim:TendstoUniformlyOn (fun n x=>A n x/powerTail beta n) a atTop S):
 ∀x∈S,|a x|≤C:=by
 intro x hx
 have h:∀ᶠn:ℕ in atTop,|A n x/powerTail beta n|≤C:=Eventually.of_forall (fun n=>by
  rw [abs_of_nonneg (div_nonneg (hA n x hx).1 (powerTail_pos beta n).le)]
  exact (div_le_iff₀ (powerTail_pos beta n)).mpr (hA n x hx).2)
 exact le_of_tendsto (hlim.tendsto_at hx).abs h

/-- Midpoint truncation restores an ALL-degree bound for negative power
roots. Both endpoint halves use e=0 or e=1 of this exact formula. -/
lemma half_root_uniform_bound {α:Type*}(S:Set α)(A:ℕ→α→ℝ)(beta C:ℝ)
 (hbeta:beta≤0)(hC:0≤C)(hA:∀n x,x∈S→0≤A n x ∧ A n x≤C*powerTail beta n)
 (e n j:ℕ)(x:α)(hx:x∈S):
 ‖if 2*j+e≤n then A (n-j) x/powerTail beta n else 0‖≤C*(2:ℝ)^(-beta):=by
 split_ifs with hnj
 · have hj:j≤n:=by omega
   have hR:(2:ℝ)*(j:ℝ)≤(n:ℝ):=by exact_mod_cast (show 2*j≤n by omega)
   have hLarge:((n:ℝ)+1)/2≤((n-j:ℕ):ℝ)+1:=by rw [Nat.cast_sub hj];linarith
   rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hA (n-j) x hx).1 (powerTail_pos beta n).le)]
   apply (div_le_iff₀ (powerTail_pos beta n)).mpr
   calc
    _≤C*powerTail beta (n-j):=(hA (n-j) x hx).2
    _≤C*((2:ℝ)^(-beta)*powerTail beta n):=
     mul_le_mul_of_nonneg_left (large_index_decay beta hbeta n (n-j) hLarge) hC
    _=_:=by ring
 · simpa only [norm_zero] using mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)

lemma half_root_uniform_tendsto {α:Type*}(S:Set α)(A:ℕ→α→ℝ)(a:α→ℝ)
 (beta C:ℝ)(hC:0≤C)(hA:∀n x,x∈S→0≤A n x ∧ A n x≤C*powerTail beta n)
 (hlim:TendstoUniformlyOn (fun n x=>A n x/powerTail beta n) a atTop S)(e j:ℕ):
 TendstoUniformlyOn (fun n x=>if 2*j+e≤n then A (n-j) x/powerTail beta n else 0)
  a atTop S:=by
 have hshift:TendstoUniformlyOn (fun n x=>A (n-j) x/powerTail beta (n-j)) a atTop S:=by
  intro U hU
  exact (tendsto_sub_atTop_nat j).eventually (hlim U hU)
 have hr:Tendsto (fun n:ℕ=>powerTail beta (n-j)/powerTail beta n) atTop (𝓝 1):=by
  have h:=backward_power_ratio_tendsto j beta
  apply h.congr'
  exact Eventually.of_forall (fun n=>by
   dsimp only [powerTail]
   simp only [Real.rpow_eq_pow]
   rw [Real.div_rpow (by positivity) (by positivity)])
 have hb:=uniform_power_tail_limit_bound S A a beta C hA hlim
 have h:=uniform_mul_scalar S (fun n x=>A (n-j) x/powerTail beta (n-j)) a
  (fun n=>powerTail beta (n-j)/powerTail beta n) 1 C hC hb hshift hr
 have h':TendstoUniformlyOn (fun n x=>(A (n-j) x/powerTail beta (n-j))*
   (powerTail beta (n-j)/powerTail beta n)) a atTop S:=by simpa only [mul_one] using h
 apply h'.congr
 filter_upwards [eventually_ge_atTop (2*j+e)] with n hn
 intro x _
 simp only [ite_eq_left hn]
 exact div_mul_div_cancel₀ (powerTail_pos beta (n-j)).ne'

end WP.V5.SphereCap
