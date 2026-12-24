import Papers.WP.Proof.Geometry.ActualModifiedL2.WholeL2
import Papers.WP.Proof.Spectral.ActualFilledLowSpace.MassDetection
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FilledL2Transfer
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ModifiedL2
open WP.V5.Spectral.FilledLowSpace
open Set MeasureTheory
open Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- The constructed modification respects ORIGINAL almost-everywhere
representatives. No pointwise centre condition is imposed on an L2 class. -/
lemma extension_ae_congr {f g:OrbitSurface C.lift.group→ℂ}
 (h:f=ᵐ[OrbitSurface.area C.lift.group]g):
 extendFunction C f=ᵐ[filledModifiedMeasure C]extendFunction C g:=by
 obtain ⟨K,_hK,hdom⟩:=modified_old_finite_domination C
 have hfg:f=ᵐ[modifiedOldMeasure C]g:=
   (Measure.absolutelyContinuous_of_le_smul hdom).ae_le h
 change ∀ᵐp ∂filledModifiedMeasure C,extendFunction C f p=extendFunction C g p
 rw [filledModifiedMeasure,(oldPoint_isOpenEmbedding C.lift.group).measurableEmbedding.ae_map_iff]
 filter_upwards [hfg] with q hq
 simpa only [extendFunction_old] using hq

/-- SAME raw filling, now well-defined on the actual complex L2 classes. -/
def fillingL2 : Lp ℂ 2 (OrbitSurface.area C.lift.group)→ₗ[ℂ]Lp ℂ 2 (filledModifiedMeasure C) where
 toFun u:=(original_filled_memLp_modified C u (Lp.memLp u)).toLp (extendFunction C u)
 map_add' u v:=by
   apply Lp.ext
   have h:=extension_ae_congr C (Lp.coeFn_add u v)
   filter_upwards [(original_filled_memLp_modified C (((u+v):Lp ℂ 2 (OrbitSurface.area C.lift.group)):OrbitSurface C.lift.group→ℂ) (Lp.memLp (u+v))).coeFn_toLp,
     (original_filled_memLp_modified C u (Lp.memLp u)).coeFn_toLp,
     (original_filled_memLp_modified C v (Lp.memLp v)).coeFn_toLp,
     Lp.coeFn_add ((original_filled_memLp_modified C u (Lp.memLp u)).toLp (extendFunction C u))
       ((original_filled_memLp_modified C v (Lp.memLp v)).toLp (extendFunction C v)),h] with p h1 h2 h3 h4 h5
   rw [h1,h4]
   simp only [Pi.add_apply]
   rw [h2,h3,h5]
   exact congrFun (map_add (filledExtension C) (u:OrbitSurface C.lift.group→ℂ) v) p
 map_smul' a u:=by
   apply Lp.ext
   have h:=extension_ae_congr C (Lp.coeFn_smul a u)
   filter_upwards [(original_filled_memLp_modified C (((a •u):Lp ℂ 2 (OrbitSurface.area C.lift.group)):OrbitSurface C.lift.group→ℂ) (Lp.memLp (a •u))).coeFn_toLp,
     (original_filled_memLp_modified C u (Lp.memLp u)).coeFn_toLp,
     Lp.coeFn_smul a ((original_filled_memLp_modified C u (Lp.memLp u)).toLp (extendFunction C u)),h] with p h1 h2 h3 h4
   simp only [RingHom.id_apply]
   rw [h1,h3]
   simp only [Pi.smul_apply]
   rw [h2,h4]
   exact congrFun (map_smul (filledExtension C) a (u:OrbitSurface C.lift.group→ℂ)) p

lemma fillingL2_coe (u:Lp ℂ 2 (OrbitSurface.area C.lift.group)):
 fillingL2 C u=ᵐ[filledModifiedMeasure C]extendFunction C u:=
 (original_filled_memLp_modified C u (Lp.memLp u)).coeFn_toLp

/-- A genuine finite bound depending on this fixed surface ONLY, used for
continuity. It is not the paper's uniform reverse 9/8 norm estimate. -/
theorem fillingL2_bounded :∃B:ℝ,∀u:Lp ℂ 2 (OrbitSurface.area C.lift.group),
 ‖fillingL2 C u‖ ≤ B*‖u‖:=by
 obtain ⟨K,hK,hdom⟩:=modified_old_finite_domination C
 let r:ℝ:=(1/(2:ℝ≥0∞)).toReal
 have hr:0 ≤ r:=ENNReal.toReal_nonneg
 have hKr:K^r≠⊤:=by simp [ENNReal.rpow_eq_top_iff,hK,hr.not_gt]
 refine ⟨(K^r).toReal,?_⟩
 intro u
 have h:=eLpNorm_le_of_measure_le_smul hdom (f:=(u:OrbitSurface C.lift.group→ℂ)) (p:=2)
 have he:eLpNorm (fillingL2 C u) 2 (filledModifiedMeasure C)=eLpNorm (u:OrbitSurface C.lift.group→ℂ) 2 (modifiedOldMeasure C):=by
   rw [eLpNorm_congr_ae (fillingL2_coe C u),filledModifiedMeasure,
     (oldPoint_isOpenEmbedding C.lift.group).measurableEmbedding.eLpNorm_map_measure]
   congr 1
   funext q
   exact extendFunction_old C u q
 have ht:K^r*eLpNorm (u:OrbitSurface C.lift.group→ℂ) 2 (OrbitSurface.area C.lift.group)≠⊤:=
   ENNReal.mul_ne_top hKr (Lp.eLpNorm_ne_top u)
 have hh:=ENNReal.toReal_mono ht h
 rw [ENNReal.toReal_mul] at hh
 simpa only [Lp.norm_def,he,r,smul_eq_mul] using hh

/-- The actual continuous complex-linear L2 filling; no H1 theorem or
Sobolev density is assumed in this construction. -/
def fillingL2Continuous : Lp ℂ 2 (OrbitSurface.area C.lift.group)→L[ℂ]Lp ℂ 2 (filledModifiedMeasure C):=
 (fillingL2 C).mkContinuousOfExistsBound (fillingL2_bounded C)

lemma fillingL2Continuous_apply (u:Lp ℂ 2 (OrbitSurface.area C.lift.group)):
 fillingL2Continuous C u=fillingL2 C u:=rfl

/-- The operator uses precisely the original raw filling on every L2
representative; changing the representative changes neither L2 class. -/
theorem fillingL2Continuous_toLp (f:OrbitSurface C.lift.group→ℂ)
 (hf:MemLp f 2 (OrbitSurface.area C.lift.group)):
 fillingL2Continuous C (hf.toLp f)=
   (original_filled_memLp_modified C f hf).toLp (extendFunction C f):=by
 apply Lp.ext
 have hh:=extension_ae_congr C hf.coeFn_toLp
 filter_upwards [fillingL2_coe C (hf.toLp f),hh,
   (original_filled_memLp_modified C f hf).coeFn_toLp] with p h1 h2 h3
 exact h1.trans (h2.trans h3.symm)

/-- Strong original L2 convergence gives strong convergence of the SAME
filled functions. This asserts no source Sobolev density. -/
theorem fillingL2Continuous_tendsto
 (u:ℕ→Lp ℂ 2 (OrbitSurface.area C.lift.group))
 (v:Lp ℂ 2 (OrbitSurface.area C.lift.group))
 (hu:Tendsto u atTop (nhds v)):
 Tendsto (fun i=>fillingL2Continuous C (u i)) atTop
   (nhds (fillingL2Continuous C v)):=
 (fillingL2Continuous C).continuous.continuousAt.tendsto.comp hu

/-- The constructed filling loses no ORIGINAL L2 class. The full modified
density is genuinely positive, including the collars and the old core. -/
theorem fillingL2Continuous_injective:Function.Injective (fillingL2Continuous C):=by
 intro u v huv
 apply Lp.ext
 have huv':fillingL2 C u=fillingL2 C v:=huv
 have hu:=fillingL2_coe C u
 rw [huv'] at hu
 have he:=hu.symm.trans (fillingL2_coe C v)
 change ∀ᵐp ∂filledModifiedMeasure C,extendFunction C u p=extendFunction C v p at he
 rw [filledModifiedMeasure] at he
 have hm:∀ᵐq ∂modifiedOldMeasure C,
   extendFunction C u (oldPoint C.lift.group q)=extendFunction C v (oldPoint C.lift.group q):=
   (oldPoint_isOpenEmbedding C.lift.group).measurableEmbedding.ae_map_iff.mp he
 have ho:∀ᵐq ∂OrbitSurface.area C.lift.group,
   extendFunction C u (oldPoint C.lift.group q)=extendFunction C v (oldPoint C.lift.group q):=
   (original_area_absolutelyContinuous_modified C).ae_eq hm
 filter_upwards [ho] with q hq
 simpa only [extendFunction_old] using hq

end WP.V5.Spectral.FilledL2Transfer
