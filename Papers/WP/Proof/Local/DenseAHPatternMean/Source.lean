import Papers.WP.Proof.Local.DenseAHPatternMean.Density

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v w
namespace WP.V5.DenseAHMean
open Set Filter MeasureTheory WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.SourceSlotRealization
open WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.CutEdgeReindex WP.V5.OuterAssembly
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit WP.V5.Local.SphereFamily
open WP.V5.NonsimplePatternMean WP.V5.OriginalLeadingPattern
open WP.V5.Stage1.OrbitalEndpoint
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource S M)
 {k:ℕ}(p:SlotPattern k)

include W0 S N in
/-- Actual fixed-pattern AH first mean in source n scale. The prelimit
uses the COMPLETE actual finite-genus kernel. -/
theorem actual_pattern_n_mean_tendsto_dense (h a:ℕ)(st:WP.Stable h (a+k))
    (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
    (f:ℝ→ℝ)(T B W:ℝ)(hf:HuangTest f T B)(hW:0 ≤ W):
    Tendsto (fun m=>(∫y,patternDensity M p h a st f T (gs m) (ns m) y
      ∂orderedLengthMeasure (Fintype.card p.Edge) W)/(ns m:ℝ)) atTop
      (𝓝 (∫y:PositiveLengths (Fintype.card p.Edge),
        patternAverage M p h a st f T y*(∏e,y.val e)*
          criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val
        ∂orderedLengthMeasure (Fintype.card p.Edge) W)) := by
  have hm:=actual_pattern_n_mean_uniform_dense W0 S M N p h a st gs ns hg hd T B W hf.1 hf.2.1 hW
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  obtain ⟨m0,hm0⟩:=hm.2.2 (eps/2) (by positivity)
  exact ⟨m0,fun m hh=>by
    simpa only [Real.dist_eq] using lt_of_le_of_lt (hm0 m hh f hf) (by linarith)⟩

/-- Every nonplanar selected root, internal pair or nonsingleton exterior
block has zero critical kernel, by the actual source candidate catalogue. -/
theorem actual_critical_model_shape_zero (h a:ℕ)
    (hn:¬(h=0 ∧ p.pairs=∅ ∧ ∀b∈p.blocks,b.card=1))
    (x:Fin (Fintype.card p.Edge)→ℝ):
    criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) x=0 := by
  unfold criticalModel
  apply Finset.sum_eq_zero
  intro z hz
  exact False.elim (hn (candidate_original_shape p h z hz))

theorem actual_critical_nonplanar_integral_zero (h a:ℕ)(st:WP.Stable h (a+k))
    (hn:¬(h=0 ∧ p.pairs=∅ ∧ ∀b∈p.blocks,b.card=1))(f:ℝ→ℝ)(T W:ℝ):
    (∫y:PositiveLengths (Fintype.card p.Edge),
      patternAverage M p h a st f T y*(∏e,y.val e)*
        criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val
      ∂orderedLengthMeasure (Fintype.card p.Edge) W)=0 := by
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall (fun y=>by
    dsimp only
    rw [actual_critical_model_shape_zero (G:=G) p h a hn,mul_zero]
    rfl)

include W0 S N in
/-- Genuine actual dense pattern mean equals the original Ω∞ type, with
all repetitions and exact a!, k!, physical P and xc^-1 normalization. -/
theorem actual_planar_pattern_dense_mean (hb:∀b∈p.blocks,b.card=1)(hp:p.pairs=∅)
    (a:ℕ)(st:WP.Stable 0 (a+k))(gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
    (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
    Tendsto (fun m=>(k.factorial:ℝ)⁻¹*
      (∫y,patternDensity M p 0 a st f T (gs m) (ns m) y
        ∂orderedLengthMeasure (Fintype.card p.Edge) (2*T))/(ns m:ℝ)) atTop
      (𝓝 (criticalTypeFunctional M a k st f T)) := by
  have ht:=(actual_pattern_n_mean_tendsto_dense W0 S M N p 0 a st gs ns hg hd f T B (2*T)
    hf (by have hh:=hf.1;positivity)).const_mul (k.factorial:ℝ)⁻¹
  rw [actual_critical_planar_integral_eq_type W0 S M N p hb hp a st f T B hf] at ht
  exact ht.congr' (Eventually.of_forall (fun _=>by ring))

include W0 S N in
theorem actual_nonplanar_pattern_dense_mean_zero (h a:ℕ)(st:WP.Stable h (a+k))
    (hn:¬(h=0 ∧ p.pairs=∅ ∧ ∀b∈p.blocks,b.card=1))
    (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
    (f:ℝ→ℝ)(T B W:ℝ)(hf:HuangTest f T B)(hW:0 ≤ W):
    Tendsto (fun m=>(∫y,patternDensity M p h a st f T (gs m) (ns m) y
      ∂orderedLengthMeasure (Fintype.card p.Edge) W)/(ns m:ℝ)) atTop (𝓝 0) := by
  have ht:=actual_pattern_n_mean_tendsto_dense W0 S M N p h a st gs ns hg hd f T B W hf hW
  rw [actual_critical_nonplanar_integral_zero M p h a st hn f T W] at ht
  exact ht

end WP.V5.DenseAHMean
