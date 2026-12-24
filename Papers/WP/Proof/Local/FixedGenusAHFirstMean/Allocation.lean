import Papers.WP.Proof.Local.FixedGenusAHFirstMean.Pattern
import Papers.WP.Proof.Local.DenseNonsimpleFirstMean.Model

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v w
namespace WP.V5.FixedAHMean
open Set Filter MeasureTheory WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.SourceSlotRealization
open WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.CutEdgeReindex WP.V5.OuterAssembly WP.V5.CompleteMean
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit WP.V5.Local.SphereFamily
open WP.V5.NonsimplePatternMean WP.V5.DenseNonsimpleMean WP.V5.NonsimpleFiniteMean
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource S M)

include W0 S N in
/-- Complete actual allocation convergence in 1/n scale, before ambient
recording. No finite-positive-density interchange is used. -/
theorem actual_finite_fixed_genus_allocation_mean
 (g:ℕ)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun m=>finiteNAllocationMean M g m f T) atTop
  (𝓝 (finiteCriticalAllocation M f T)):=by
 unfold finiteNAllocationMean finiteCriticalAllocation
 apply tendsto_finsetSum
 intro k _
 apply tendsto_finsetSum
 intro h _
 apply tendsto_finsetSum
 intro a _
 apply tendsto_finsetSum
 intro p _
 by_cases hb:p.blocks.Nonempty
 · simp only [dite_eq_left hb]
   by_cases st:WP.Stable h.val (a.val+k.val)
   · simp only [dite_eq_left st]
     simpa only [criticalPatternIntegral] using
      (actual_pattern_n_mean_tendsto_fixed_genus W0 S M N (p.exterior hb) h.val a.val st
       g f T B (2*T) hf (by have hT:=hf.1;positivity)).const_mul ((k.val.factorial:ℝ)⁻¹)
   · simp only [dite_eq_right st]
     exact tendsto_const_nhds
 · simp only [dite_eq_right hb]
   exact tendsto_const_nhds

end WP.V5.FixedAHMean
