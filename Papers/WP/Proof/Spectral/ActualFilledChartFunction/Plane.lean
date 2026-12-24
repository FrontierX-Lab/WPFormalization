import Papers.WP.Proof.Spectral.ActualFilledChartFunction.Function
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.ActualEnergyTargets

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ChartFunctionControl
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.ModifiedArea
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

/-- EXACT original Cartesian volume conversion. No norm-isometry of
the max-norm product plane with the Euclidean complex line is asserted. -/
lemma complex_plane_preimage_memLp (S:Set ℂ)(hS:MeasurableSet S)
 (g:ℂ→ℂ)(hg:MemLp g 2 ((volume:Measure ℂ).restrict S)):
 MemLp (fun p:Plane=>g (Complex.measurableEquivRealProd.symm p))
   2 ((volume:Measure Plane).restrict (Complex.measurableEquivRealProd.symm ⁻¹' S)):=by
 exact hg.comp_measurePreserving
   ((MeasurePreserving.symm Complex.measurableEquivRealProd
     Complex.volume_preserving_equiv_real_prod).restrict_preimage hS)

lemma complex_plane_preimage_eLpNorm (S:Set ℂ)(hS:MeasurableSet S)
 (g:ℂ→ℂ)(hg:AEStronglyMeasurable g ((volume:Measure ℂ).restrict S)):
 eLpNorm (fun p:Plane=>g (Complex.measurableEquivRealProd.symm p))
   2 ((volume:Measure Plane).restrict (Complex.measurableEquivRealProd.symm ⁻¹' S))=
 eLpNorm g 2 ((volume:Measure ℂ).restrict S):=by
 exact eLpNorm_comp_measurePreserving hg
   ((MeasurePreserving.symm Complex.measurableEquivRealProd
     Complex.volume_preserving_equiv_real_prod).restrict_preimage hS)

variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- The original REAL-product chart function is locally L2 for ANY
genuine filled-L2 function, including compacts containing the centre. -/
theorem plane_compact_chart_function_memLp (i:ℕ)(K:Set Plane)(hK:IsCompact K)
 (hKU:K⊆Complex.measurableEquivRealProd.symm ⁻¹' ((actualAtlas C).chart i).target)
 (f:FilledPoint C.lift.group→ℂ)(hf:MemLp f 2 (filledModifiedMeasure C)):
 MemLp (fun p:Plane=>f (((actualAtlas C).chart i).symm
   (Complex.measurableEquivRealProd.symm p))) 2 ((volume:Measure Plane).restrict K):=by
 let Kc:=Complex.measurableEquivRealProd.symm '' K
 have hKc:IsCompact Kc:=hK.image Complex.equivRealProdCLM.symm.continuous
 have hKcU:Kc⊆((actualAtlas C).chart i).target:=by
   rintro z ⟨p,hp,rfl⟩
   exact hKU hp
 have hm:=compact_chart_function_memLp C i Kc hKc hKcU f hf
 have hmp:MeasurePreserving Complex.measurableEquivRealProd.symm
   ((volume:Measure Plane).restrict K) ((volume:Measure ℂ).restrict Kc):=
   (MeasurePreserving.symm Complex.measurableEquivRealProd
     Complex.volume_preserving_equiv_real_prod).restrict_image_emb
       Complex.measurableEquivRealProd.symm.measurableEmbedding K
 exact hm.comp_measurePreserving hmp

/-- Strong filled-L2 convergence transports to the SAME original
real-product chart function on each compact set, with the actual unit
Jacobian and no change of energy or angular normalization. -/
theorem plane_compact_chart_function_L2_tendsto (i:ℕ)(K:Set Plane)(hK:IsCompact K)
 (hKU:K⊆Complex.measurableEquivRealProd.symm ⁻¹' ((actualAtlas C).chart i).target)
 (F:ℕ→FilledPoint C.lift.group→ℂ)(f:FilledPoint C.lift.group→ℂ)
 (hF:∀j,MemLp (F j) 2 (filledModifiedMeasure C))
 (hf:MemLp f 2 (filledModifiedMeasure C))
 (h:Tendsto (fun j=>eLpNorm (F j-f) 2 (filledModifiedMeasure C)) atTop (nhds 0)):
 Tendsto (fun j=>eLpNorm
   (fun p:Plane=>F j (((actualAtlas C).chart i).symm (Complex.measurableEquivRealProd.symm p))-
     f (((actualAtlas C).chart i).symm (Complex.measurableEquivRealProd.symm p)))
   2 ((volume:Measure Plane).restrict K)) atTop (nhds 0):=by
 let Kc:=Complex.measurableEquivRealProd.symm '' K
 have hKc:IsCompact Kc:=hK.image Complex.equivRealProdCLM.symm.continuous
 have hKcU:Kc⊆((actualAtlas C).chart i).target:=by
   rintro z ⟨p,hp,rfl⟩
   exact hKU hp
 have hmp:MeasurePreserving Complex.measurableEquivRealProd.symm
   ((volume:Measure Plane).restrict K) ((volume:Measure ℂ).restrict Kc):=
   (MeasurePreserving.symm Complex.measurableEquivRealProd
     Complex.volume_preserving_equiv_real_prod).restrict_image_emb
       Complex.measurableEquivRealProd.symm.measurableEmbedding K
 have he (j:ℕ):eLpNorm
   (fun p:Plane=>F j (((actualAtlas C).chart i).symm (Complex.measurableEquivRealProd.symm p))-
     f (((actualAtlas C).chart i).symm (Complex.measurableEquivRealProd.symm p)))
   2 ((volume:Measure Plane).restrict K)=
   eLpNorm (fun z:ℂ=>F j (((actualAtlas C).chart i).symm z)-f (((actualAtlas C).chart i).symm z))
     2 ((volume:Measure ℂ).restrict Kc):=
   eLpNorm_comp_measurePreserving
     (compact_chart_function_memLp C i Kc hKc hKcU (F j-f) ((hF j).sub hf)).aestronglyMeasurable hmp
 have ht:=compact_chart_function_L2_tendsto C i Kc hKc hKcU F f hF hf h
 exact ht.congr' (Eventually.of_forall fun j=>(he j).symm)

end WP.V5.Spectral.ChartFunctionControl
