import Papers.WP.Proof.Spectral.Huang.NonseparatingFirst.NonseparatingFirstCoefficient
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.FixedCuspStepLimit

noncomputable section
universe u v
namespace WP.V5.Spectral.GeneralLeadingVolumeProof
open WP WP.External WP.V5.Spectral.NonseparatingFirstProof
  WP.V5.Spectral.LeadingPantsVolumeProof Filter
open scoped Topology

/-- Ordinary leading convergence recovered from a genuine first residual
limit, before taking any inverseLimit coefficient. -/
lemma leading_limit_of_first_residual (f scale:ℕ→ℝ)(a₀ a₁:ℝ)
    (hs:Tendsto scale atTop atTop)
    (hf:Tendsto (fun i=>scale i*(f i-a₀)) atTop (𝓝 a₁)) :
    Tendsto f atTop (𝓝 a₀) := by
  have hz:Tendsto (fun i=>f i-a₀) atTop (𝓝 0) := by
    apply (hf.div_atTop hs).congr'
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with i hi
    field_simp [ne_of_gt hi]
  simpa only [sub_add_cancel,zero_add] using hz.add_const a₀

/-- Actual fixed handle step, including n=0; no chosen volume or coefficient. -/
theorem actual_handle_step_tendsto {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)(n:ℕ) :
    Tendsto (fun g:ℕ=>cuspVolume G (g-1) (n+2)/cuspVolume G g n)
      atTop (𝓝 1) := by
  have h:=leading_limit_of_first_residual (fun g=>huangNonseparatingKernel G g n 0)
    (fun g=>(g:ℝ)) (firstBoundaryProfile 0^2) (firstNonseparatingValue n 0)
    tendsto_natCast_atTop_atTop (actual_nonseparating_first_residual_limit G n 0 (le_refl 0))
  have hz : Fin.append (fun _:Fin n=>(0:ℝ)) (fun _:Fin 2=>0)=(fun _:Fin (n+2)=>0) := by
    funext i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  unfold huangNonseparatingKernel at h
  rw [hz] at h
  simpa only [cuspVolume,firstBoundaryProfile,ite_true,one_pow] using h

/-- Needed nonvanishing comes from the already proved actual cusp-step
limit; no all-genus volume positivity premise is introduced. -/
lemma cusp_volume_eventually_ne_zero {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)(n:ℕ) :
    ∀ᶠg:ℕ in atTop,cuspVolume G g n≠0 := by
  filter_upwards [(fixed_cusp_step_tendsto G n).eventually_ne (one_ne_zero: (1:ℝ)≠0)] with g hg
  exact (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hg).2).2

end WP.V5.Spectral.GeneralLeadingVolumeProof
