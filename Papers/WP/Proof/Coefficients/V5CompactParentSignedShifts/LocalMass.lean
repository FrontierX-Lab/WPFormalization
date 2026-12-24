import Papers.WP.Proof.Coefficients.V5CompactParentSignedShifts.Variance

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
namespace WP.V5.Stage1.CompactParent
open Set Filter

/-- The mature same-parent-x LLT at its ACTUAL model center, with no exact
mean identity for the coefficient law imposed. This is a generic numerical
implication; the actual saddle producer below proves the center identity. -/
theorem center_scaled_mass_tendsto (P : PsiTheory) (gs : ℕ → ℕ) (xs : ℕ → ℝ) (ms : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hx : ∀ j, xs j∈Ioo (0 : ℝ) xCritical)
    (hm : Tendsto ms atTop atTop)
    (hcenter : ∀ j, (ms j : ℝ)=(complexity (gs j) 1 : ℝ)*Psi (xs j)) :
    Tendsto (fun j => Real.sqrt ((complexity (gs j) 1 : ℝ)*euler Psi (xs j))*
      cuspMass P (gs j) 1 (ms j) (xs j)) atTop (𝓝 ((1 : ℝ)/Real.sqrt (2*Real.pi))) := by
  have hmu : Tendsto (fun j => (complexity (gs j) 1 : ℝ)*Psi (xs j)) atTop atTop := by
    apply (tendsto_natCast_atTop_iff.mpr hm).congr'
    exact Eventually.of_forall hcenter
  have hstd : Tendsto (fun j => ((ms j : ℝ)-(complexity (gs j) 1 : ℝ)*Psi (xs j))/
      Real.sqrt ((complexity (gs j) 1 : ℝ)*euler Psi (xs j))) atTop (𝓝 (0 : ℝ)) := by
    have he : (fun j => ((ms j : ℝ)-(complexity (gs j) 1 : ℝ)*Psi (xs j))/
      Real.sqrt ((complexity (gs j) 1 : ℝ)*euler Psi (xs j)))=fun _ => (0 : ℝ) := by
      funext j
      rw [hcenter j,sub_self,zero_div]
    rw [he]
    exact tendsto_const_nhds
  have ht := cusp_local_limit_of_quantitative_proof P 1 (by omega) gs xs ms 0 hg hx hmu hstd
  simpa only [zero_pow (by norm_num : 2≠0),neg_zero,zero_div,Real.exp_zero] using ht

/-- The SAME-parent-x LLT also handles every fixed signed displacement,
including forward shifts. The actual model sigma is literal; its divergence
is an intermediate generic condition discharged from compact Euler bounds. -/
theorem signed_scaled_mass_tendsto (P : PsiTheory) (gs : ℕ → ℕ) (xs : ℕ → ℝ) (ms : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hx : ∀ j, xs j∈Ioo (0 : ℝ) xCritical)
    (hm : Tendsto ms atTop atTop)
    (hcenter : ∀ j, (ms j : ℝ)=(complexity (gs j) 1 : ℝ)*Psi (xs j))
    (hσ : Tendsto (fun j => Real.sqrt ((complexity (gs j) 1 : ℝ)*euler Psi (xs j))) atTop atTop)
    (s : ℤ) :
    Tendsto (fun j => Real.sqrt ((complexity (gs j) 1 : ℝ)*euler Psi (xs j))*
      cuspMass P (gs j) 1 (((ms j : ℤ)-s).toNat) (xs j)) atTop (𝓝 ((1 : ℝ)/Real.sqrt (2*Real.pi))) := by
  have hmu : Tendsto (fun j => (complexity (gs j) 1 : ℝ)*Psi (xs j)) atTop atTop := by
    apply (tendsto_natCast_atTop_iff.mpr hm).congr'
    exact Eventually.of_forall hcenter
  have hstd : Tendsto (fun j => (((((ms j : ℤ)-s).toNat : ℕ) : ℝ)-
      (complexity (gs j) 1 : ℝ)*Psi (xs j))/Real.sqrt ((complexity (gs j) 1 : ℝ)*euler Psi (xs j)))
      atTop (𝓝 (0 : ℝ)) := by
    apply (hσ.const_div_atTop (-(s : ℝ))).congr'
    filter_upwards [signed_index_eventually ms hm s] with j hj
    rw [hj.2,←hcenter j]
    ring
  have ht := cusp_local_limit_of_quantitative_proof P 1 (by omega) gs xs
    (fun j => ((ms j : ℤ)-s).toNat) 0 hg hx hmu hstd
  simpa only [zero_pow (by norm_num : 2≠0),neg_zero,zero_div,Real.exp_zero] using ht

end WP.V5.Stage1.CompactParent
