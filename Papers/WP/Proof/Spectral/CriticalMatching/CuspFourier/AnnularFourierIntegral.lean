import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.ProjectedPeriodBand
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.HorizontalFubini
import Papers.WP.Proof.Spectral.CriticalMatching.CuspObservation.NormalizedObservation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.CuspFourier
open Set MeasureTheory Filter
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- The existing physical horocycle point uses the literal real and imaginary
coordinates of the SAME point; no logarithmic/physical-height swap occurs. -/
theorem upperPoint_coordinates (z : ℍ) : Cusps.upperPoint z.re ⟨z.im,z.im_pos⟩=z := by
  apply UpperHalfPlane.ext
  change (z.re : ℂ)+(z.im : ℂ)*Complex.I=(z : ℂ)
  exact Complex.re_add_im _

theorem atlas_pullback_physical (Γ : Subgroup SL(2,ℝ)) (C : Cusps.CuspAtlas Γ)
    (f : ActualPDE.Surface Γ → ℂ) (j : Fin C.count) (z : ℍ) :
    Cusps.pullback C f j z.re z.im=f (OrbitSurface.projection Γ (C.scaling j • z)) := by
  change (if hy : 0<z.im then f (Cusps.horocyclePoint Γ (C.scaling j) z.re ⟨z.im,hy⟩) else 0)=_
  rw [dite_eq_left z.im_pos]
  exact congrArg (fun w : ℍ => f (OrbitSurface.projection Γ (C.scaling j • w))) (upperPoint_coordinates z)

/-- Fubini on the actual annulus of an embedded normalized period band. -/
theorem actual_annulus_fourier_integral_of_embedded (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)
    (j : Fin C.count) (a b : ℝ) (ha0 : 0 < a)
    (hInj : InjOn (OrbitSurface.projection Γ) (framedPhysicalBand (C.scaling j) a b))
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    Integrable (fun p : ℝ × ℝ => ((1/p.2^2:ℝ):ℂ)*Cusps.pullback C f j p.1 p.2)
      (((volume : Measure ℝ).restrict (Ico 0 1)).prod (volume.restrict (Icc a b))) ∧
    (∫ x in physicalCuspAnnulus Γ (C.scaling j) a b,f x ∂ActualPDE.surfaceArea Γ)=
      ∫ p : ℝ × ℝ,((1/p.2^2:ℝ):ℂ)*Cusps.pullback C f j p.1 p.2
        ∂((volume : Measure ℝ).restrict (Ico 0 1)).prod (volume.restrict (Icc a b)) := by
  let B := physicalCuspAnnulus Γ (C.scaling j) a b
  let R := (Ico (0:ℝ) 1) ×ˢ Icc a b
  let F := fun p : ℝ × ℝ => Cusps.pullback C f j p.1 p.2
  let xy := fun z : ℍ => (z.re,z.im)
  obtain ⟨_,hfin,hMP⟩ := physical_annulus_measure_dictionary_of_embedded Γ
    (C.scaling j) a b ha0 hInj
  have hi : Integrable f ((ActualPDE.surfaceArea Γ).restrict B) :=
    (integrableOn_Lp_of_measure_ne_top (hf.toLp f) (by norm_num) hfin).congr
      (ae_restrict_of_ae hf.coeFn_toLp)
  have hLiftInt := hMP.integrable_comp_of_integrable hi
  have hCoord : MeasurePreserving xy ((volume : Measure ℍ).restrict (physicalPeriodBand a b))
      (((volume.prod volume).restrict R).withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (1/p.2^2))) :=
    ⟨by fun_prop,physical_period_area_map a b ha0⟩
  have hxy : MeasurableEmbedding xy :=
    Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
  have hFInt : Integrable F (((volume.prod volume).restrict R).withDensity
      (fun p : ℝ × ℝ => ENNReal.ofReal (1/p.2^2))) := by
    apply (hCoord.integrable_comp_emb hxy).mp
    exact hLiftInt.congr (Eventually.of_forall fun z => (atlas_pullback_physical Γ C f j z).symm)
  have hI := (integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hFInt
  have hnonneg (p : ℝ × ℝ) : 0≤1/p.2^2 := by positivity
  have hWeighted : Integrable (fun p : ℝ × ℝ => ((1/p.2^2:ℝ):ℂ)*F p)
      (((volume : Measure ℝ).restrict (Ico 0 1)).prod (volume.restrict (Icc a b))) := by
    simpa only [Measure.prod_restrict,ENNReal.toReal_ofReal (hnonneg _),Complex.real_smul] using hI
  refine ⟨hWeighted,?_⟩
  calc
    (∫ x in B,f x ∂ActualPDE.surfaceArea Γ) =
        ∫ x,f x ∂Measure.map (fun z : ℍ => OrbitSurface.projection Γ (C.scaling j • z))
          ((volume : Measure ℍ).restrict (physicalPeriodBand a b)) := by rw [hMP.map_eq]
    _ = ∫ z in physicalPeriodBand a b,f (OrbitSurface.projection Γ (C.scaling j • z)) := by
      apply integral_map hMP.measurable.aemeasurable
      rw [hMP.map_eq]
      exact hi.aestronglyMeasurable
    _ = ∫ z in physicalPeriodBand a b,F (xy z) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => (atlas_pullback_physical Γ C f j z).symm
    _ = ∫ p,F p ∂((volume.prod volume).restrict R).withDensity
        (fun p : ℝ × ℝ => ENNReal.ofReal (1/p.2^2)) := hCoord.integral_comp hxy F
    _ = _ := by
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hnonneg _),Complex.real_smul,Measure.prod_restrict]
      rfl

/-- SAME-cusp actual-area Fubini dictionary. Product integrability is derived
from actual L² and the genuine finite annulus, not added as a result field.
The formula uses the original horizontal Fourier pullback of the SAME atlas. -/
theorem actual_annulus_fourier_integral (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)
    (j : Fin C.count) (a b : ℝ) (ha : 1/(2*Real.sinh (1/4))<a)
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    Integrable (fun p : ℝ × ℝ => ((1/p.2^2:ℝ):ℂ)*Cusps.pullback C f j p.1 p.2)
      (((volume : Measure ℝ).restrict (Ico 0 1)).prod (volume.restrict (Icc a b))) ∧
    (∫ x in physicalCuspAnnulus Γ (C.scaling j) a b,f x ∂ActualPDE.surfaceArea Γ)=
      ∫ p : ℝ × ℝ,((1/p.2^2:ℝ):ℂ)*Cusps.pullback C f j p.1 p.2
        ∂((volume : Measure ℝ).restrict (Ico 0 1)).prod (volume.restrict (Icc a b)) := by
  exact actual_annulus_fourier_integral_of_embedded Γ C j a b
    (lt_trans (by positivity : 0 < 1/(2*Real.sinh (1/4))) ha)
    (physical_annulus_quarter_injOn Γ (C.generator j) (atlas_generator_primitive Γ C j)
      (C.scaling j) (atlas_generator_signed_frame Γ C j) a b ha) f hf

/-- The horizontal zero term forces zero integral on every compact
embedded annulus in the same actual normalized cusp. -/
theorem zero_constant_terms_embedded_annulus_integral (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)
    (j : Fin C.count) (a b : ℝ) (ha : 0 < a)
    (hInj : InjOn (OrbitSurface.projection Γ) (framedPhysicalBand (C.scaling j) a b))
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 (ActualPDE.surfaceArea Γ))
    (hz : Cusps.HasZeroConstantTerms C f) :
    (∫ x in physicalCuspAnnulus Γ (C.scaling j) a b,f x ∂ActualPDE.surfaceArea Γ)=0 := by
  obtain ⟨hi,he⟩ := actual_annulus_fourier_integral_of_embedded Γ C j a b ha hInj f hf
  rw [he]
  exact horizontal_zero_weighted_band _ a b ha hi (hz.2 j)

/-- The actual integral on a genuine deep SAME-atlas annulus vanishes for
every actual L² representative with the original all-positive-height zero
Fourier terms. Fubini and integrability have already been supplied above. -/
theorem zero_constant_terms_annulus_integral (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)
    (j : Fin C.count) (a b : ℝ) (ha : 1/(2*Real.sinh (1/4))<a)
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 (ActualPDE.surfaceArea Γ))
    (hz : Cusps.HasZeroConstantTerms C f) :
    (∫ x in physicalCuspAnnulus Γ (C.scaling j) a b,f x ∂ActualPDE.surfaceArea Γ)=0 := by
  obtain ⟨hi,he⟩ := actual_annulus_fourier_integral Γ C j a b ha f hf
  rw [he]
  exact horizontal_zero_weighted_band _ a b
    (lt_trans (by positivity : 0<1/(2*Real.sinh (1/4))) ha) hi (hz.2 j)

end WP.V5.Stage1.CuspFourier
