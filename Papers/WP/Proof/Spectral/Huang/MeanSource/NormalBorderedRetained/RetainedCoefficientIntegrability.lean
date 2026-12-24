import Papers.WP.Proof.Spectral.Huang.Nonsimple.RetainedCoefficientIntegrability
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.FibreIntegrable

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.NormalBorderedRetained
open WP WP.External WP.V5.Spectral.RetainedProof Set MeasureTheory Finset Real Filter
open WP.V5.Spectral.RawFollowup
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open scoped _root_.Topology


theorem actual_retained_coefficient_integrable {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)(h a k:ℕ)(hs:Stable h (a+k))(p:CarrierPattern k)
    (n R j:ℕ)(f:ℝ→ℝ)(T B:ℝ)(hk:1 ≤ k)(hf:HuangTest f T B) :
    Integrable (fun y=>edgeFibre A h a k hs p f T y*
      retainedKernelCoefficient G p n h a R j (p.slotLengths y)) volume := by
  have hst : 3 ≤ 2*h+a+k := by unfold Stable at hs;omega
  obtain ⟨M,hM,hbound⟩ := actual_retained_coefficient_bounded P G p n h a R j hst T hf.1
  obtain ⟨K,hK,hweighted⟩ := actual_weighted_fibre_integrable A Bsrc Wsrc Dsrc
  have hmeas := retained_kernel_coefficient_comp_measurable G p (clampedSlots p)
    (clampedSlots_continuous p).measurable (clampedSlots_nonneg p) n h a R j hs
  have hi := (hweighted h a k hs hk p f T B M hf hM
    (fun y=>retainedKernelCoefficient G p n h a R j (clampedSlots p y)) hmeas (by
      intro y hy
      rw [clampedSlots_eq p y hy.1]
      exact hbound _ (fun i=>(p.slotLengths_positive y hy.1 i).le) hy.2)).1
  rw [fibre_weight_clamp A h a k hs p f T (retainedKernelCoefficient G p n h a R j)]
  exact hi

end WP.V5.Spectral.NormalBorderedRetained
