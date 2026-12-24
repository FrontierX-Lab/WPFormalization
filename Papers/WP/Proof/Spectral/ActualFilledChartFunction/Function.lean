import Papers.WP.Proof.Spectral.ActualFilledChartFunction.Measure

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ChartFunctionControl
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.ModifiedArea
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- Every genuine filled L2 representative pulls back to local L2 in
each SAME original chart. Compactness/positiveweight supply the bound. -/
theorem compact_chart_function_memLp (i:ℕ)(K:Set ℂ)(hK:IsCompact K)
 (hKU:K⊆((actualAtlas C).chart i).target)
 (f:FilledPoint C.lift.group→ℂ)(hf:MemLp f 2 (filledModifiedMeasure C)):
 MemLp (fun z=>f (((actualAtlas C).chart i).symm z)) 2 ((volume:Measure ℂ).restrict K):=by
 obtain ⟨B,_hB,hdom⟩:=inverse_chart_compact_measure_domination C i K hK hKU
 have hg:MemLp f 2 (Measure.map ((actualAtlas C).chart i).symm (volume.restrict K)):=
   (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hdom
 have hinv:AEMeasurable ((actualAtlas C).chart i).symm ((volume:Measure ℂ).restrict K):=
   (((actualAtlas C).chart i).continuousOn_symm.mono hKU).aemeasurable hK.measurableSet
 exact hg.comp_of_map hinv

/-- Actual strong filled-L2 convergence gives strong LOCAL coordinate
L2 convergence of the SAME functions, including compacts containing a
filled centre. No supplied chart limit or result field is needed. -/
theorem compact_chart_function_L2_tendsto (i:ℕ)(K:Set ℂ)(hK:IsCompact K)
 (hKU:K⊆((actualAtlas C).chart i).target)
 (F:ℕ→FilledPoint C.lift.group→ℂ)(f:FilledPoint C.lift.group→ℂ)
 (hF:∀j,MemLp (F j) 2 (filledModifiedMeasure C))
 (hf:MemLp f 2 (filledModifiedMeasure C))
 (h:Tendsto (fun j=>eLpNorm (F j-f) 2 (filledModifiedMeasure C)) atTop (nhds 0)):
 Tendsto (fun j=>eLpNorm
   (fun z=>F j (((actualAtlas C).chart i).symm z)-f (((actualAtlas C).chart i).symm z))
   2 ((volume:Measure ℂ).restrict K)) atTop (nhds 0):=by
 obtain ⟨B,_hB,hdom⟩:=inverse_chart_compact_measure_domination C i K hK hKU
 let r:ℝ:=(1/(2:ℝ≥0∞)).toReal
 have hr:0 ≤ r:=ENNReal.toReal_nonneg
 have hc:(ENNReal.ofReal B)^r≠⊤:=by
   simp [ENNReal.rpow_eq_top_iff,hr.not_gt]
 have hinv:AEMeasurable ((actualAtlas C).chart i).symm ((volume:Measure ℂ).restrict K):=
   (((actualAtlas C).chart i).continuousOn_symm.mono hKU).aemeasurable hK.measurableSet
 have hbound (j:ℕ):eLpNorm
   (fun z=>F j (((actualAtlas C).chart i).symm z)-f (((actualAtlas C).chart i).symm z))
   2 ((volume:Measure ℂ).restrict K) ≤
   (ENNReal.ofReal B)^r*eLpNorm (F j-f) 2 (filledModifiedMeasure C):=by
   have hg:MemLp (F j-f) 2 (Measure.map ((actualAtlas C).chart i).symm (volume.restrict K)):=
     (((hF j).sub hf).smul_measure ENNReal.ofReal_ne_top).mono_measure hdom
   have ht:=eLpNorm_le_of_measure_le_smul hdom (f:=F j-f) (p:=2)
   rw [eLpNorm_map_measure hg.aestronglyMeasurable hinv] at ht
   exact ht
 have ht:=ENNReal.Tendsto.const_mul (a:=(ENNReal.ofReal B)^r) h (Or.inr hc)
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
   (by simpa only [mul_zero] using ht)
 · exact Eventually.of_forall fun _=>bot_le
 · exact Eventually.of_forall hbound

end WP.V5.Spectral.ChartFunctionControl
