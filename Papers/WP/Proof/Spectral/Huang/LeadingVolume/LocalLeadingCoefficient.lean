import Papers.WP.Proof.Spectral.Huang.LeadingVolume.LeadingShiftedVolume

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.V5.Spectral.RetainedProof Filter
open scoped Topology

/-- Zero order of the literal recursive inverse-limit family is its ordinary
limit, rather than a coefficient value assumed from an asymptotic result. -/
lemma inverse_limit_coefficient_zero (f scale:ℕ→ℝ) :
    WP.HigherOrder.inverseLimitCoefficient f scale 0=limUnder atTop f := by
  rw [WP.HigherOrder.inverseLimitCoefficient_eq]
  simp only [pow_zero,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,one_mul]

/-- True Q0=product Phi for the needed delta1/no-genus-loss actual volume
ratio. No local shifted-volume classical theorem is invoked by this proof. -/
theorem local_leading_coefficient_eq_profile {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (z ell:ℕ)(hm:1 ≤ z+ell)(x:Fin ell→ℝ)(hx:∀i,0 ≤ x i) :
    localShiftedCoefficient G (z+ell+1) 0 1 z ell x 0=
      ∏i:Fin ell,boundaryFactor 0 (x i) := by
  unfold localShiftedCoefficient
  rw [inverse_limit_coefficient_zero]
  have ht := (local_leading_ratio_tendsto G z ell hm x hx).comp (tendsto_add_atTop_nat 3)
  simpa only [Function.comp_def,Nat.add_zero,pow_one] using ht.limUnder_eq

/-- The exact leading coefficient used by the sole quadratic two-cusp pants
carrier, with original n and physical waist s retained. -/
theorem two_cusp_pants_leading {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (n:ℕ)(hn:2 ≤ n)(s:ℝ)(hs:0 ≤ s) :
    localShiftedCoefficient G n 0 1 (n-2) 1 (fun _=>s) 0=
      (if s=0 then 1 else Real.sinh (s/2)/(s/2)) := by
  have ht := local_leading_coefficient_eq_profile G (n-2) 1 (by omega) (fun _=>s) (fun _=>hs)
  rw [show n-2+1+1=n by omega] at ht
  simpa only [Fin.prod_univ_one,(boundary_factor_endpoints s).1] using ht

end WP.V5.Spectral.LeadingPantsVolumeProof
