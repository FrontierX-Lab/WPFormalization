import Papers.WP.Proof.Local.FixedGenusAHFirstMean.Mean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v w
namespace WP.V5.FixedAHMean
open Set Filter MeasureTheory WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.SourceSlotRealization
open WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.CutEdgeReindex WP.V5.OuterAssembly
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit WP.V5.Local.SphereFamily
open WP.V5.NonsimplePatternMean WP.V5.OriginalLeadingPattern
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource S M)
 {k:ℕ}(p:SlotPattern k)

include W0 S N in
/-- Actual fixed-pattern AH first mean in source n scale. The prelimit
uses the COMPLETE actual finite-genus kernel. -/
theorem actual_pattern_n_mean_tendsto_fixed_genus (h a:ℕ)(st:WP.Stable h (a+k))
    (g:ℕ)
    (f:ℝ→ℝ)(T B W:ℝ)(hf:HuangTest f T B)(hW:0 ≤ W):
    Tendsto (fun m=>(∫y,patternDensity M p h a st f T g m y
      ∂orderedLengthMeasure (Fintype.card p.Edge) W)/(m:ℝ)) atTop
      (𝓝 (∫y:PositiveLengths (Fintype.card p.Edge),
        patternAverage M p h a st f T y*(∏e,y.val e)*
          criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val
        ∂orderedLengthMeasure (Fintype.card p.Edge) W)) := by
  have hm:=actual_pattern_n_mean_uniform_fixed_genus W0 S M N p h a st g T B W hf.1 hf.2.1 hW
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  obtain ⟨m0,hm0⟩:=hm.2.2 (eps/2) (by positivity)
  exact ⟨m0,fun m hh=>by
    simpa only [Real.dist_eq] using lt_of_le_of_lt (hm0 m hh f hf) (by linarith)⟩

end WP.V5.FixedAHMean
