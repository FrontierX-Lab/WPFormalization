import Mathlib
import Mathlib.Topology.UniformSpace.UniformConvergence

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Filter Set
open scoped Topology
namespace WP.V5.FixedGenusCap

/-- Tannery on the product filter preserves a full parameter-box
uniformity. No compactness, regularity or measurable choice is used. -/
lemma uniform_tsum_errors {α:Type*}(S:Set α)(e:ℕ→ℕ→α→ℝ)(u:ℕ→ℝ)
 (hu:Summable u)(hlim:∀j,TendstoUniformlyOn (fun n x=>e n j x) (fun _=>0) atTop S)
 (hbound:∀ᶠn:ℕ in atTop,∀x∈S,∀j,‖e n j x‖≤u j):
 TendstoUniformlyOn (fun n x=>∑'j,e n j x) (fun _=>0) atTop S:=by
 have hL(j:ℕ):Tendsto (fun q:ℕ×α=>e q.1 j q.2) (atTop×ˢprincipal S) (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  rw [eventually_prod_principal_iff]
  simpa only [Real.dist_eq,sub_zero,zero_sub,abs_neg] using
   Metric.tendstoUniformlyOn_iff.mp (hlim j) eps heps
 have hB:∀ᶠq:ℕ×α in atTop×ˢprincipal S,∀j,‖e q.1 j q.2‖≤u j:=by
  simpa only [eventually_prod_principal_iff] using hbound
 have hT:=tendsto_tsum_of_dominated_convergence hu hL hB
 simp only [tsum_zero] at hT
 apply Metric.tendstoUniformlyOn_iff.mpr
 intro eps heps
 have h:∀ᶠq:ℕ×α in atTop×ˢprincipal S,dist (∑'j,e q.1 j q.2) 0<eps:=
  Metric.tendsto_nhds.mp hT eps heps
 simpa only [eventually_prod_principal_iff,Real.dist_eq,sub_zero,zero_sub,abs_neg] using h

/-- A uniform root limit can be multiplied by a varying cap coefficient
and summed against its genuine summable envelope. This is an error
identity, so the cap parameter itself need not converge. -/
lemma uniform_summable_root_errors {α:Type*}(S:Set α)(R:ℕ→ℕ→α→ℝ)
 (r:α→ℝ)(B:ℕ→α→ℝ)(u:ℕ→ℝ)(K J:ℝ)
 (hK:0≤K)(hJ:0≤J)(hu:Summable u)(hu0:∀j,0≤u j)
 (hR:∀j,TendstoUniformlyOn (fun n x=>R n j x) r atTop S)
 (hRB:∀ᶠn:ℕ in atTop,∀x∈S,∀j,‖R n j x‖≤K)
 (hr:∀x∈S,‖r x‖≤J)(hB:∀j x,x∈S→‖B j x‖≤u j):
 TendstoUniformlyOn (fun n x=>∑'j,(R n j x-r x)*B j x) (fun _=>0) atTop S:=by
 apply uniform_tsum_errors S _ (fun j=>(K+J)*u j) (hu.mul_left (K+J))
 · intro j
   apply Metric.tendstoUniformlyOn_iff.mpr
   intro eps heps
   have hdelta:0<eps/(u j+1):=div_pos heps (by linarith [hu0 j])
   have he:=Metric.tendstoUniformlyOn_iff.mp (hR j) (eps/(u j+1)) hdelta
   filter_upwards [he] with n hn
   intro x hx
   have hdiff:‖R n j x-r x‖<eps/(u j+1):=by
    simpa only [Real.norm_eq_abs,Real.dist_eq,abs_sub_comm] using hn x hx
   have hmul:‖(R n j x-r x)*B j x‖≤‖R n j x-r x‖*u j:=by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB j x hx) (norm_nonneg _)
   have hsmall:‖R n j x-r x‖*u j<eps:=by
    have hdiff':‖R n j x-r x‖*(u j+1)<eps:=(lt_div_iff₀ (by linarith [hu0 j])).mp hdiff
    nlinarith [norm_nonneg (R n j x-r x)]
   simpa only [Real.dist_eq,zero_sub,abs_neg,Real.norm_eq_abs] using hmul.trans_lt hsmall
 · filter_upwards [hRB] with n hn
   intro x hx j
   calc
    _=‖R n j x-r x‖*‖B j x‖:=norm_mul _ _
    _≤(‖R n j x‖+‖r x‖)*‖B j x‖:=mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _≤(K+J)*u j:=mul_le_mul (add_le_add (hn x hx j) (hr x hx)) (hB j x hx)
     (norm_nonneg _) (by positivity)

end WP.V5.FixedGenusCap
