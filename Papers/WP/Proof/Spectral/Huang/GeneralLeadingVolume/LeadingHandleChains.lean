import Papers.WP.Proof.Spectral.Huang.GeneralLeadingVolume.LeadingHandleRatios

noncomputable section
universe u v
namespace WP.V5.Spectral.GeneralLeadingVolumeProof
open WP WP.External Filter
open scoped Topology

/-- Every fixed finite handle chain on the same G. The intermediate volume
cancellation is justified by a true eventual nonzero ratio. -/
theorem actual_handle_chain_tendsto {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)(H n:ℕ) :
    Tendsto (fun g:ℕ=>cuspVolume G g (n+2*H)/cuspVolume G (g+H) n)
      atTop (𝓝 1) := by
  induction H generalizing n with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [cusp_volume_eventually_ne_zero G n] with g hg
    simp only [mul_zero,add_zero,div_self hg]
  | succ H ih =>
    have hs: Tendsto (fun g:ℕ=>cuspVolume G (g+H) (n+2)/cuspVolume G (g+(H+1)) n)
        atTop (𝓝 1) := by
      have ht := (actual_handle_step_tendsto G n).comp (tendsto_add_atTop_nat (H+1))
      simpa only [Function.comp_def,show ∀g:ℕ,g+(H+1)-1=g+H by omega] using ht
    have ht := (ih (n+2)).mul hs
    simp only [one_mul] at ht
    apply ht.congr'
    filter_upwards [hs.eventually_ne (one_ne_zero: (1:ℝ)≠0)] with g hg
    have hv : cuspVolume G (g+H) (n+2)≠0 := (div_ne_zero_iff.mp hg).1
    rw [show n+2+2*H=n+2*(H+1) by omega,div_mul_div_cancel₀ hv]

/-- A fixed genus shift preserves the original genus scaling at leading
order. This is ordinary real arithmetic, including the discarded g=0 prefix. -/
lemma shifted_genus_scale_tendsto (H:ℕ) :
    Tendsto (fun g:ℕ=>((g+H:ℕ):ℝ)/(g:ℝ)) atTop (𝓝 1) := by
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (H:ℝ)).const_add 1
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with g hg
  have hg0 : (g:ℝ)≠0 := by exact_mod_cast (by omega: g≠0)
  push_cast
  field_simp [hg0]

end WP.V5.Spectral.GeneralLeadingVolumeProof
