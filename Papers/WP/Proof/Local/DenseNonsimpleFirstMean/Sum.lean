import Papers.WP.Proof.Local.DenseAHPatternMean.Source
import Papers.WP.Proof.Local.NonsimpleFiniteMean.Sum

/-! ALL original finite root/pattern allocations with actual AH, before
any global ambient-recording identification. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.DenseNonsimpleMean
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.SourceSlotRealization WP.V5.RootRegularity WP.V5.CutEdgeReindex
open WP.V5.SourceUnbox
open WP.V5.GenuineChildCut WP.V5.OuterAssembly WP.V5.CompleteMean
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit WP.V5.NonsimplePatternMean
open WP.V5.Stage1.NonsimpleFunctional WP.V5.OriginalLeadingPattern
open WP.V5.DenseAHMean WP.V5.NonsimpleFiniteMean WP.V5.Local.SphereFamily WP.V5.Stage1.OrbitalEndpoint

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)

/-- The actual finite allocation mean in the original source cusp scale.
Every original genus, cusp and full-slot pattern is retained. -/
def finiteNAllocationMean (g n:ℕ)(f:ℝ→ℝ)(T:ℝ):ℝ:=
 ∑k:Fin (typeRange T),∑h:Fin (typeRange T),∑a:Fin (typeRange T),
  ∑p:FullSlotPattern k.val,if hb:p.blocks.Nonempty then
   if st:WP.Stable h.val (a.val+k.val) then
    (k.val.factorial:ℝ)⁻¹*((∫y:PositiveLengths (Fintype.card (p.exterior hb).Edge),
      patternDensity M (p.exterior hb) h.val a.val st f T g n y
      ∂orderedLengthMeasure (Fintype.card (p.exterior hb).Edge) (2*T))/(n:ℝ))
   else 0 else 0

/-- The same actual AH pattern with the proved critical kernel. -/
def criticalPatternIntegral {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
 (f:ℝ→ℝ)(T:ℝ):ℝ:=
 (k.factorial:ℝ)⁻¹*(∫y:PositiveLengths (Fintype.card p.Edge),
  patternAverage M p h a st f T y*(∏e,y.val e)*
   criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val
   ∂orderedLengthMeasure (Fintype.card p.Edge) (2*T))

def finiteCriticalAllocation (f:ℝ→ℝ)(T:ℝ):ℝ:=
 ∑k:Fin (typeRange T),∑h:Fin (typeRange T),∑a:Fin (typeRange T),
  ∑p:FullSlotPattern k.val,if hb:p.blocks.Nonempty then
   if st:WP.Stable h.val (a.val+k.val) then
    criticalPatternIntegral M (p.exterior hb) h.val a.val st f T else 0 else 0

/-- Pure exact change of the actual g normalization to the source n
normalization; it is not a new asymptotic hypothesis. -/
theorem finiteNAllocationMean_eq (g n:ℕ)(hg:g≠0)(f:ℝ→ℝ)(T:ℝ):
 finiteNAllocationMean M g n f T=(g:ℝ)/(n:ℝ)*finiteAllocationMean M g n f T:=by
 unfold finiteNAllocationMean finiteAllocationMean
 simp_rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro k _
 apply Finset.sum_congr rfl
 intro h _
 apply Finset.sum_congr rfl
 intro a _
 apply Finset.sum_congr rfl
 intro p _
 by_cases hb:p.blocks.Nonempty
 · simp only [dite_eq_left hb]
   by_cases st:WP.Stable h.val (a.val+k.val)
   · simp only [dite_eq_left st]
     have hgr:(g:ℝ)≠0:=Nat.cast_ne_zero.mpr hg
     field_simp
   · simp only [dite_eq_right st,mul_zero]
 · simp only [dite_eq_right hb,mul_zero]

variable {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (N:NativeBorderedFamilySource S M)

include W0 S N in
/-- Complete actual allocation convergence in 1/n scale, before ambient
recording. No finite-positive-density interchange is used. -/
theorem actual_finite_dense_allocation_mean
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun m=>finiteNAllocationMean M (gs m) (ns m) f T) atTop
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
      (actual_pattern_n_mean_tendsto_dense W0 S M N (p.exterior hb) h.val a.val st
       gs ns hg hd f T B (2*T) hf (by have hT:=hf.1;positivity)).const_mul ((k.val.factorial:ℝ)⁻¹)
   · simp only [dite_eq_right st]
     exact tendsto_const_nhds
 · simp only [dite_eq_right hb]
   exact tendsto_const_nhds

end WP.V5.DenseNonsimpleMean
