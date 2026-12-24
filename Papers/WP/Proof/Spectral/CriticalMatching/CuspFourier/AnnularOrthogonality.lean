import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AnnularFourierIntegral
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.ClosedBandIdentification
import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.ObservationNormalization

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.CuspFourier
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.CuspObservation WP.V5.Stage1.MovingObservation
open scoped UpperHalfPlane MatrixGroups BigOperators

/-- On any actual embedded normalized cusp band, the observation is
orthogonal to the entire cuspidal closed subspace. -/
theorem embedded_physical_annulus_observation_cuspidal_orthogonal (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)
    (j : Fin C.count) (a b : ℝ) (ha : 0 < a)
    (hInj : InjOn (OrbitSurface.projection Γ) (framedPhysicalBand (C.scaling j) a b)) :
    let A := physicalCuspAnnulus Γ (C.scaling j) a b
    let data := physical_annulus_measure_dictionary_of_embedded Γ (C.scaling j) a b ha hInj
    normalizedObservationL2 Γ A data.1 data.2.1 ∈ (Cusps.cuspidalSubspace C)ᗮ := by
  dsimp only
  let A := physicalCuspAnnulus Γ (C.scaling j) a b
  let data := physical_annulus_measure_dictionary_of_embedded Γ (C.scaling j) a b ha hInj
  let h := normalizedObservationL2 Γ A data.1 data.2.1
  change h ∈ ((Submodule.span ℂ (Cusps.cuspClasses C)).topologicalClosure)ᗮ
  rw [Submodule.orthogonal_closure]
  have hle : Submodule.span ℂ (Cusps.cuspClasses C) ≤ (innerSL ℂ h).ker := by
    apply Submodule.span_le.mpr
    rintro v ⟨f,hf,rfl,hzero⟩
    change inner ℂ h (hf.toLp f) = 0
    rw [actual_observation_inner_eq_integral,
      zero_constant_terms_embedded_annulus_integral Γ C j a b ha hInj f hf hzero,zero_mul]
  exact (Submodule.mem_orthogonal' _ _).mpr (fun v hv => hle hv)

/-- The original normalized observation annihilates every finite combination
of actual cuspidal eigenfunctions, with their eigenvalues allowed to vary. -/
theorem embedded_physical_annulus_cuspidal_eigencombination_zero (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)
    (j : Fin C.count) (a b : ℝ) (ha : 0 < a)
    (hInj : InjOn (OrbitSurface.projection Γ) (framedPhysicalBand (C.scaling j) a b))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    {ι : Type*} [Fintype ι] (ell : ι → ℝ) (v : ι → ActualPDE.L2Space Γ) (coefficient : ι → ℂ)
    (hV : ∀ i, v i ∈ Cusps.cuspidalEigenspace C hG (ell i)) :
    let A := physicalCuspAnnulus Γ (C.scaling j) a b
    let data := physical_annulus_measure_dictionary_of_embedded Γ (C.scaling j) a b ha hInj
    inner ℂ (∑ i, coefficient i • v i) (normalizedObservationL2 Γ A data.1 data.2.1) = 0 := by
  classical
  dsimp only
  have hSum : (∑ i, coefficient i • v i) ∈ Cusps.cuspidalSubspace C := by
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hV i).2
  exact (Submodule.mem_orthogonal _ _).mp
    (embedded_physical_annulus_observation_cuspidal_orthogonal Γ C j a b ha hInj)
      _ hSum

/-- Actual same-atlas annulus observation annihilates the ENTIRE literal
cuspidal closedspan. The representative zero Fourier terms, actual area
Fubini and closure continuity are proved in sequence; no observation-zero
field or CuspClosureIdentification assumption is introduced. -/
theorem physical_annular_observation_cuspidal_orthogonal (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)
    (j : Fin C.count) (a b : ℝ) (ha : 1/(2*Real.sinh (1/4))<a)
    (hA : MeasurableSet (physicalCuspAnnulus Γ (C.scaling j) a b))
    (hfin : ActualPDE.surfaceArea Γ (physicalCuspAnnulus Γ (C.scaling j) a b)≠⊤) :
    normalizedObservationL2 Γ (physicalCuspAnnulus Γ (C.scaling j) a b) hA hfin ∈
      (Cusps.cuspidalSubspace C)ᗮ := by
  exact embedded_physical_annulus_observation_cuspidal_orthogonal Γ C j a b
    (lt_trans (by positivity : 0 < 1/(2*Real.sinh (1/4))) ha)
    (physical_annulus_quarter_injOn Γ (C.generator j) (atlas_generator_primitive Γ C j)
      (C.scaling j) (atlas_generator_signed_frame Γ C j) a b ha)

/-- The paper's original actual closed logheight bands have the SAME
orthogonality. E<1/4 implies the genuine uniform quarter-strip depth;
there is NO hypothesis involving the arbitrary atlas.height. -/
theorem atlas_closed_band_observation_cuspidal_orthogonal (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)
    (j : Fin C.count) (e E : ℝ) (he : 0<e) (heE : e<E) (hE : E<1/4)
    (hA : MeasurableSet (actualCuspBand Γ (C.generator j) (C.scaling j) 1
      (atlas_generator_signed_frame Γ C j) (cuspCutHeight 1 E) (cuspCutHeight 1 e)))
    (hfin : ActualPDE.surfaceArea Γ (actualCuspBand Γ (C.generator j) (C.scaling j) 1
      (atlas_generator_signed_frame Γ C j) (cuspCutHeight 1 E) (cuspCutHeight 1 e))≠⊤) :
    normalizedObservationL2 Γ (actualCuspBand Γ (C.generator j) (C.scaling j) 1
      (atlas_generator_signed_frame Γ C j) (cuspCutHeight 1 E) (cuspCutHeight 1 e)) hA hfin ∈
        (Cusps.cuspidalSubspace C)ᗮ := by
  let A := actualCuspBand Γ (C.generator j) (C.scaling j) 1
    (atlas_generator_signed_frame Γ C j) (cuspCutHeight 1 E) (cuspCutHeight 1 e)
  let a := Real.exp (cuspCutHeight 1 E)
  let b := Real.exp (cuspCutHeight 1 e)
  have hQuarter : Real.exp (cuspCutHeight 1 (1/4))=1/(2*Real.sinh (1/4)) := by
    rw [cuspCutHeight,abs_one,Real.exp_log (by positivity : 0<1/(2*Real.sinh (1/4)))]
  have hDepth : 1/(2*Real.sinh (1/4))<a := by
    have ht := Real.exp_lt_exp.mpr (cuspCutHeight_strictAnti 1 (by norm_num) (he.trans heE) hE)
    rw [hQuarter] at ht
    exact ht
  have hSet : A=physicalCuspAnnulus Γ (C.scaling j) a b := by
    have ht := actualCuspBand_eq_physicalCuspAnnulus Γ (C.generator j)
      (C.scaling j) (atlas_generator_signed_frame Γ C j) a b (Real.exp_pos _) (Real.exp_pos _)
    change actualCuspBand Γ (C.generator j) (C.scaling j) 1
      (atlas_generator_signed_frame Γ C j) (Real.log (Real.exp (cuspCutHeight 1 E)))
        (Real.log (Real.exp (cuspCutHeight 1 e)))=physicalCuspAnnulus Γ (C.scaling j) a b at ht
    rw [Real.log_exp,Real.log_exp] at ht
    exact ht
  have hA' : MeasurableSet (physicalCuspAnnulus Γ (C.scaling j) a b) := hSet ▸ hA
  have hfin' : ActualPDE.surfaceArea Γ (physicalCuspAnnulus Γ (C.scaling j) a b)≠⊤ := hSet ▸ hfin
  have hvec (B : Set (ActualPDE.Surface Γ)) (hB : MeasurableSet B)
      (hfinB : ActualPDE.surfaceArea Γ B≠⊤) (hs : A=B) :
      normalizedObservationL2 Γ A hA hfin=normalizedObservationL2 Γ B hB hfinB := by
    cases hs
    rfl
  rw [hvec _ hA' hfin' hSet]
  exact physical_annular_observation_cuspidal_orthogonal Γ C j a b hDepth hA' hfin'

/-- In particular every actual cuspidal eigensection, with all its
multiplicity, is annihilated. The stronger closedspan result above avoids
choosing a false pointwise representative of an arbitrary L² class. -/
theorem cuspidal_eigenspace_annular_observation_zero (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (j : Fin C.count) (a b : ℝ) (ha : 1/(2*Real.sinh (1/4))<a)
    (hA : MeasurableSet (physicalCuspAnnulus Γ (C.scaling j) a b))
    (hfin : ActualPDE.surfaceArea Γ (physicalCuspAnnulus Γ (C.scaling j) a b)≠⊤)
    (lam : ℝ) (v : ActualPDE.L2Space Γ) (hv : v∈Cusps.cuspidalEigenspace C hG lam) :
    inner ℂ (normalizedObservationL2 Γ (physicalCuspAnnulus Γ (C.scaling j) a b) hA hfin) v=0 :=
  Submodule.inner_left_of_mem_orthogonal hv.2
    (physical_annular_observation_cuspidal_orthogonal Γ C j a b ha hA hfin)

end WP.V5.Stage1.CuspFourier
