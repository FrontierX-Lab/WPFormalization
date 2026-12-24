import Papers.WP.Proof.Geometry.ActualFilledWeightArea.Whole

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ChartFunctionControl
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.ModifiedArea
open WP.V5.Geometry.ConformalNormal
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- Positive ACTUAL weight on the specified compact chart gives a real
finite domination constant. No uniform chart or geometry bound is assumed. -/
theorem compact_coordinate_measure_domination (i:ℕ)(K:Set ℂ)(hK:IsCompact K)
 (hKU:K⊆((actualAtlas C).chart i).target):
 ∃B:ℝ,0<B ∧ (volume:Measure ℂ).restrict K ≤
   ENNReal.ofReal B • (coordinateArea (actualWeight C) i).restrict ((actualAtlas C).chart i).target:=by
 classical
 by_cases hne:K.Nonempty
 · let w:=actualWeight C
   obtain ⟨z0,hz0,hmin⟩:=hK.exists_isMinOn hne ((w.continuous i).mono hKU)
   have hm:0<w.weight i z0:=w.positive i z0 (hKU hz0)
   let B:ℝ:=(w.weight i z0)⁻¹
   have hB:0<B:=inv_pos.mpr hm
   have hlo:∀z∈K,(1:ℝ≥0∞)≤ENNReal.ofReal B*ENNReal.ofReal (w.weight i z):=by
     intro z hz
     have hb:=mul_le_mul_of_nonneg_left (hmin hz) hB.le
     rw [inv_mul_cancel₀ hm.ne'] at hb
     rw [←ENNReal.ofReal_mul hB.le]
     exact (by norm_num : (1:ℝ≥0∞)=ENNReal.ofReal 1) ▸ ENNReal.ofReal_le_ofReal hb
   have hs:(volume.restrict K).withDensity (1:ℂ→ℝ≥0∞) ≤
     (volume.restrict K).withDensity
       (ENNReal.ofReal B • fun z=>ENNReal.ofReal (w.weight i z)):=by
     apply withDensity_mono
     filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
     exact hlo z hz
   rw [withDensity_one,withDensity_smul' _ _ ENNReal.ofReal_ne_top,
     ←restrict_withDensity hK.measurableSet] at hs
   refine ⟨B,hB,hs.trans ?_⟩
   gcongr
   exact le_rfl
 · refine ⟨1,by norm_num,?_⟩
   have he:K=∅:=Set.not_nonempty_iff_eq_empty.mp hne
   simp only [he,Measure.restrict_empty]
   exact Measure.le_iff.mpr (fun _ _=>by simp)

/-- The SAME actual inverse chart on a compact coordinate set pushes
Lebesgue measure below a finite multiple of the ORIGINAL filled measure.
The auxiliary global Borel map equals the actual inverse on its whole
target; no replacement chart or area is introduced. -/
theorem inverse_chart_compact_measure_domination (i:ℕ)(K:Set ℂ)(hK:IsCompact K)
 (hKU:K⊆((actualAtlas C).chart i).target):
 ∃B:ℝ,0<B ∧ Measure.map ((actualAtlas C).chart i).symm ((volume:Measure ℂ).restrict K) ≤
   ENNReal.ofReal B • filledModifiedMeasure C:=by
 classical
 obtain ⟨B,hB,hdom⟩:=compact_coordinate_measure_domination C i K hK hKU
 let A:=actualAtlas C
 let U:=(A.chart i).target
 let p0:FilledPoint C.lift.group:=Classical.choice inferInstance
 let t:ℂ→FilledPoint C.lift.group:=U.piecewise (A.chart i).symm (fun _=>p0)
 have ht:Measurable t:=(A.chart i).continuousOn_symm.measurable_piecewise
   continuousOn_const (A.chart i).open_target.measurableSet
 have heK:(A.chart i).symm=ᵐ[(volume:Measure ℂ).restrict K]t:=by
   filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
   exact (Set.piecewise_eq_of_mem _ _ _ (hKU hz)).symm
 have heU:t=ᵐ[(coordinateArea (actualWeight C) i).restrict U](A.chart i).symm:=by
   filter_upwards [ae_restrict_mem (A.chart i).open_target.measurableSet] with z hz
   exact Set.piecewise_eq_of_mem _ _ _ hz
 refine ⟨B,hB,?_⟩
 calc
  _ = Measure.map t ((volume:Measure ℂ).restrict K):=Measure.map_congr heK
  _ ≤ Measure.map t (ENNReal.ofReal B • (coordinateArea (actualWeight C) i).restrict U):=
    Measure.map_mono hdom ht
  _ = ENNReal.ofReal B • Measure.map t ((coordinateArea (actualWeight C) i).restrict U):=
    Measure.map_smul _ ht.aemeasurable
  _ = ENNReal.ofReal B • (filledModifiedMeasure C).restrict (A.chart i).source:=by
    rw [Measure.map_congr heU,actual_chart_area_map C i]
  _ ≤ _:=by gcongr;exact Measure.restrict_le_self

end WP.V5.Spectral.ChartFunctionControl
