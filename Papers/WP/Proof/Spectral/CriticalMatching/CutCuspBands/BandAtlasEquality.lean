import Papers.WP.Proof.Spectral.CriticalMatching.CutCuspBands.PrimitiveAtlasMatch
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AnnularOrthogonality

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CutCuspBands
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CuspFourier WP.V5.Stage1.CuspObservation
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open scoped UpperHalfPlane MatrixGroups

/-- The original closed displacement-threshold annulus is independent of the
normalized frame and actual conjugate/inverse peripheral representative.
This is a SET identity, retaining both physical horocycle boundaries. -/
theorem actual_band_eq_atlas_of_conjugacy (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)
    (γ : Γ) (hγ : γ∈primitiveParabolics Γ) (P : SL(2,ℝ))
    (hf : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1)
    (j : Fin C.count) (a : Γ)
    (ha : γ=a*C.generator j*a⁻¹ ∨ γ=a*(C.generator j)⁻¹*a⁻¹)
    (e E : ℝ) (he : 0<e) (heE : e<E) (hE : E<1/4) :
    actualCuspBand Γ γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)=
      actualCuspBand Γ (C.generator j) (C.scaling j) 1 (atlas_generator_signed_frame Γ C j)
        (cuspCutHeight 1 E) (cuspCutHeight 1 e) := by
  rw [←closed_annulus_eq_actualCuspBand Γ γ hγ P 1 hf (by norm_num) e E he heE hE,
    ←closed_annulus_eq_actualCuspBand Γ (C.generator j) (atlas_generator_primitive Γ C j)
      (C.scaling j) 1 (atlas_generator_signed_frame Γ C j) (by norm_num) e E he heE hE]
  rw [cuspRegion_eq_of_conjugate_or_inverse Γ E (C.generator j) γ ⟨a,ha⟩,
    cuspRegion_eq_of_conjugate_or_inverse Γ e (C.generator j) γ ⟨a,ha⟩]

/-- On the SAME labelled actual source, EVERY genuine primitive normalized
cusp annulus has zero cuspidal observation. Its atlas class and full-band
identity are derived, not assumed as a result/observation field. -/
theorem labelled_primitive_band_cuspidal_orthogonal (Γ : SurfaceGroup) {n : ℕ}
    (C : LabelledCuspGeometry Γ n) [DiscreteTopology C.lift.group] [IsCancelSMul C.lift.group ℍ]
    (γ : C.lift.group) (hγ : γ∈primitiveParabolics C.lift.group) (P : SL(2,ℝ))
    (hf : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1)
    (e E : ℝ) (he : 0<e) (heE : e<E) (hE : E<1/4)
    (hA : MeasurableSet (actualCuspBand C.lift.group γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)))
    (hfin : ActualPDE.surfaceArea C.lift.group
      (actualCuspBand C.lift.group γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e))≠⊤) :
    normalizedObservationL2 C.lift.group
      (actualCuspBand C.lift.group γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)) hA hfin ∈
        (Cusps.cuspidalSubspace C.atlas)ᗮ := by
  obtain ⟨j,a,ha⟩ := labelled_primitive_cusp_conjugacy Γ C γ hγ P hf
  let A := actualCuspBand C.lift.group γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)
  let B := actualCuspBand C.lift.group (C.atlas.generator j) (C.atlas.scaling j) 1
    (atlas_generator_signed_frame C.lift.group C.atlas j) (cuspCutHeight 1 E) (cuspCutHeight 1 e)
  have hAB : A=B := actual_band_eq_atlas_of_conjugacy C.lift.group C.atlas γ hγ P hf j a ha e E he heE hE
  have hB : MeasurableSet B := hAB ▸ hA
  have hfinB : ActualPDE.surfaceArea C.lift.group B≠⊤ := hAB ▸ hfin
  have hvec (V : Set (ActualPDE.Surface C.lift.group)) (hV : MeasurableSet V)
      (hfinV : ActualPDE.surfaceArea C.lift.group V≠⊤) (hs : A=V) :
      normalizedObservationL2 C.lift.group A hA hfin=
        normalizedObservationL2 C.lift.group V hV hfinV := by
    cases hs
    rfl
  rw [hvec B hB hfinB hAB]
  exact atlas_closed_band_observation_cuspidal_orthogonal C.lift.group C.atlas j e E he heE hE hB hfinB

end WP.V5.Stage1.CutCuspBands
