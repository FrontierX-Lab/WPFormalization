import Papers.WP.Proof.Spectral.ActualFilledWeakArray.Components

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FilledWeakArray
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Spectral.ChartFunctionControl WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Task2.CriticalMoving
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- On each ORIGINAL first-chart cell, the SAME actual area cancels
the SAME normalized weak cotangent weight, exactly and with factor1. -/
theorem arrayComponent_cell_mass
 (D:ℕ→Plane→ℂ)(hD:∀i,Measurable (D i))(i:ℕ):
 (∫⁻p in chartCell (actualAtlas C) i,ENNReal.ofReal (‖arrayComponent C D p‖^2)
    ∂filledModifiedMeasure C)=
 ∫⁻z in coordinateCell (actualAtlas C) i,
   ENNReal.ofReal (‖D i (Complex.measurableEquivRealProd z)‖^2):=by
 let A:=actualAtlas C
 let w:=actualWeight C
 have hfun:Measurable (fun p=>ENNReal.ofReal (‖arrayComponent C D p‖^2)):=
   ((arrayComponent_measurable C D hD).norm.pow_const 2).ennreal_ofReal
 rw [←chart_cell_map_eq A w (filledModifiedMeasure C) (actual_chart_area_map C) i,
   lintegral_map' hfun.aemeasurable (inverse_aemeasurable w i)]
 have he:∀ᵐz ∂(coordinateArea w i).restrict (coordinateCell A i),
   ENNReal.ofReal (‖arrayComponent C D ((A.chart i).symm z)‖^2)=
   ENNReal.ofReal (‖D i (Complex.measurableEquivRealProd z)‖^2/w.weight i z):=by
   filter_upwards [ae_restrict_mem (coordinateCell_measurable A i)] with z hz
   rw [arrayComponent_inverse_cell C D i z hz,norm_div,Complex.norm_real,
     Real.norm_of_nonneg (Real.sqrt_nonneg _),div_pow,
     Real.sq_sqrt (w.positive i z (coordinateCell_subset A i hz)).le]
 rw [lintegral_congr_ae he,coordinateArea,restrict_withDensity (coordinateCell_measurable A i)]
 rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
   (((w.continuous i).mono (coordinateCell_subset A i)).aemeasurable
     (coordinateCell_measurable A i)).ennreal_ofReal
   (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
 apply lintegral_congr_ae
 filter_upwards [ae_restrict_mem (coordinateCell_measurable A i)] with z hz
 simp only [Pi.mul_apply]
 rw [ENNReal.ofReal_div_of_pos (w.positive i z (coordinateCell_subset A i hz))]
 exact ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr
   (w.positive i z (coordinateCell_subset A i hz))).ne' ENNReal.ofReal_ne_top

/-- Whole-chart L2 convergence controls the actual modified-area L2
convergence on its ORIGINAL first-chart cell, retaining factor1. -/
theorem arrayComponent_cell_difference_sq_le
 (D E:ℕ→Plane→ℂ)(hD:∀i,Measurable (D i))(hE:∀i,Measurable (E i))(i:ℕ):
 (eLpNorm (arrayComponent C D-arrayComponent C E) 2
   ((filledModifiedMeasure C).restrict (chartCell (actualAtlas C) i)))^2≤
 (eLpNorm (D i-E i) 2 ((volume:Measure Plane).restrict
   (Complex.measurableEquivRealProd.symm ⁻¹' ((actualAtlas C).chart i).target)))^2:=by
 let A:=actualAtlas C
 have hm:Measurable (arrayComponent C D-arrayComponent C E):=
   (arrayComponent_measurable C D hD).sub (arrayComponent_measurable C E hE)
 have hp:=eLpNorm_nnreal_pow_eq_lintegral (p:=(2:NNReal)) (by norm_num)
   (hm.aestronglyMeasurable (μ:=(filledModifiedMeasure C).restrict (chartCell A i)))
 have he:(eLpNorm (arrayComponent C D-arrayComponent C E) 2
   ((filledModifiedMeasure C).restrict (chartCell A i)))^2=
   ∫⁻p in chartCell A i,ENNReal.ofReal (‖arrayComponent C (D-E) p‖^2) ∂filledModifiedMeasure C:=by
   rw [arrayComponent_sub]
   simpa [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using hp
 rw [he,arrayComponent_cell_mass C (D-E) (fun j=>(hD j).sub (hE j)) i]
 have hg:Measurable (fun z:ℂ=>(D i-E i) (Complex.measurableEquivRealProd z)):=
   ((hD i).sub (hE i)).comp Complex.measurableEquivRealProd.measurable
 have hnorm:=complex_plane_preimage_eLpNorm (A.chart i).target (A.chart i).open_target.measurableSet
   (fun z:ℂ=>(D i-E i) (Complex.measurableEquivRealProd z)) hg.aestronglyMeasurable
 simp only [Complex.measurableEquivRealProd.apply_symm_apply] at hnorm
 rw [hnorm]
 have hr:=eLpNorm_nnreal_pow_eq_lintegral (p:=(2:NNReal)) (by norm_num)
   (hg.aestronglyMeasurable (μ:=(volume:Measure ℂ).restrict (A.chart i).target))
 rw [show (eLpNorm (fun z:ℂ=>(D i-E i) (Complex.measurableEquivRealProd z)) 2
   ((volume:Measure ℂ).restrict (A.chart i).target))^2=
   ∫⁻z in (A.chart i).target,ENNReal.ofReal (‖(D i-E i) (Complex.measurableEquivRealProd z)‖^2) by
     simpa [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using hr]
 exact lintegral_mono' (Measure.restrict_mono_set volume (coordinateCell_subset A i)) (fun _=>le_rfl)

private lemma sqrt_square (x:ℝ≥0∞): (x^2)^(1/2:ℝ)=x:=by
 rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
 norm_num

/-- Actual whole-chart convergence passes to its actual first-cell
normalized gradient, with the original weight and measure. -/
theorem arrayComponent_cell_L2_tendsto
 (D:ℕ→ℕ→Plane→ℂ)(E:ℕ→Plane→ℂ)
 (hD:∀j i,Measurable (D j i))(hE:∀i,Measurable (E i))(i:ℕ)
 (h:Tendsto (fun j=>eLpNorm (D j i-E i) 2 ((volume:Measure Plane).restrict
   (Complex.measurableEquivRealProd.symm ⁻¹' ((actualAtlas C).chart i).target))) atTop (nhds 0)):
 Tendsto (fun j=>eLpNorm (arrayComponent C (D j)-arrayComponent C E) 2
   ((filledModifiedMeasure C).restrict (chartCell (actualAtlas C) i))) atTop (nhds 0):=by
 have hs:Tendsto (fun j=>(eLpNorm (D j i-E i) 2 ((volume:Measure Plane).restrict
   (Complex.measurableEquivRealProd.symm ⁻¹' ((actualAtlas C).chart i).target)))^2) atTop (nhds 0):=by
   convert h.ennrpow_const (2:ℝ) using 1
   · funext j
     exact (ENNReal.rpow_natCast _ 2).symm
   · norm_num
 have ht:Tendsto (fun j=>(eLpNorm (arrayComponent C (D j)-arrayComponent C E) 2
   ((filledModifiedMeasure C).restrict (chartCell (actualAtlas C) i)))^2) atTop (nhds 0):=by
   apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
   · exact Eventually.of_forall fun _=>bot_le
   · exact Eventually.of_forall fun j=>arrayComponent_cell_difference_sq_le C (D j) E (hD j) hE i
 convert ht.ennrpow_const (1/2:ℝ) using 1
 · funext j
   exact (sqrt_square _).symm
 · norm_num

/-- A raw L2 limit is unique almost everywhere. This uses the actual
seminorm triangle inequality, so no representative equality is assumed. -/
lemma raw_L2_limit_unique {X:Type*}[MeasurableSpace X](mu:Measure X)
 (F:ℕ→X→ℂ)(f g:X→ℂ)
 (hf:Tendsto (fun j=>eLpNorm (F j-f) 2 mu) atTop (nhds 0))
 (hg:Tendsto (fun j=>eLpNorm (F j-g) 2 mu) atTop (nhds 0)):
 f=ᵐ[mu]g:=by
 have hb (j:ℕ):eLpNorm (f-g) 2 mu≤eLpNorm (F j-f) 2 mu+eLpNorm (F j-g) 2 mu:=by
   have he:f-g=(f-F j)+(F j-g):=by abel
   rw [he]
   exact (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞)≤2)).trans_eq
     (congrArg (fun x:ℝ≥0∞=>x+eLpNorm (F j-g) 2 mu) (eLpNorm_sub_comm f (F j) 2 mu))
 have hz:eLpNorm (f-g) 2 mu=0:=le_antisymm
   (ge_of_tendsto (by simpa using hf.add hg) (Eventually.of_forall hb)) bot_le
 have he: f-g=ᵐ[mu]0:=(eLpNorm_eq_zero_iff (by norm_num : (2:ℝ≥0∞)≠0)).mp hz
 filter_upwards [he] with x hx
 exact sub_eq_zero.mp hx

end WP.V5.Spectral.FilledWeakArray
