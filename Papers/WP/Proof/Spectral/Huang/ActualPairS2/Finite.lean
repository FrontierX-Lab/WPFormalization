import Papers.WP.Proof.Spectral.Huang.ActualPairS2.Integration

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology ENNReal
namespace WP.V5.OrbitalS2
open WP WP.External WP.Critical WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalLeadingPair
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCandidates WP.V5.SourceSlotRealization
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)

def actualModelContribution (q0 q1:ℕ×ℕ)(lam:ℝ)(f:ℝ→ℝ)(T W:ℝ):ℝ≥0∞:=
 if h0:Stable 0 (q0.1+q0.2)∧1≤q0.2 then
  if h1:Stable 0 (q1.1+q1.2)∧1≤q1.2 then
   actualModelType M q0.1 q0.2 q1.1 q1.2 h0.1 h1.1 lam f T W
  else 0
 else 0

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
theorem actual_model_contribution_le_leading (q0 q1:ℕ×ℕ)
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(W:ℝ):
 actualModelContribution M q0 q1 lam f T W≤actualLeadingContribution M q0 q1 lam f T W:=by
 unfold actualModelContribution actualLeadingContribution
 split_ifs with h0 h1
 · exact actual_model_type_le_leading M W0 Slices N _ _ _ _ h0.1 h1.1 h0.2 h1.2
    lam hlam f T B hf W
 all_goals exact le_rfl

include W0 Slices N in
/-- The FULL original c2 model, summed over all connected two-root
patterns and the actual finite AH type support, has the required leading
upper bound for a genuinely nonnegative test. -/
theorem actual_full_model_finite_sum_le_omega_sq
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t)(W:ℝ):
 (∑q0∈finiteTypeSet T,∑q1∈finiteTypeSet T,
  actualModelContribution M q0 q1 lam f T W)≤
 ENNReal.ofReal (nonsimpleFunctional M lam f T)^2:=by
 apply le_trans _ (actual_finite_leading_sum_le_omega_sq M W0 Slices N lam hlam f T B hf hpos W)
 apply Finset.sum_le_sum
 intro q0 _
 apply Finset.sum_le_sum
 intro q1 _
 exact actual_model_contribution_le_leading M W0 Slices N q0 q1 lam hlam f T B hf W

include W0 Slices N in
/-- The NN full model integral is finite by the actual Ω bound; pointwise
finite values alone are not used as an integrability substitute. -/
theorem actual_full_model_finite_sum_ne_top
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t)(W:ℝ):
 (∑q0∈finiteTypeSet T,∑q1∈finiteTypeSet T,
  actualModelContribution M q0 q1 lam f T W)≠∞:=
 ne_top_of_le_ne_top (by finiteness)
  (actual_full_model_finite_sum_le_omega_sq M W0 Slices N lam hlam f T B hf hpos W)

end WP.V5.OrbitalS2
