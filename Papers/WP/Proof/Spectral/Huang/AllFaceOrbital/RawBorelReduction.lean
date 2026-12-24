import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.Target
import Papers.WP.Proof.Local.ActualSupportFunctor.RegularityBorel

/-! The original quotient Borel structure yields exact descent from raw
Fricke measurability for the actual, selector-independent filling orbital. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w

open Set MeasureTheory

namespace WP.V5.AllFaceOrbital

open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.ActualCutFibres WP.V5.ActualSupportRegularity
open WP.V5.Local.WeilPetersson.Classical

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} (W0 : ClassicalWPSource B0)
  (h a k : ℕ) (st : WP.Stable h (a + k)) (Z : Set (Fin (a + k)))
  (sigma : Equiv.Perm (Fin (a + k))) (hSort : ∀ i, sigma i ∈ Z ↔ i.val < a)
  (d : FaceSourceSelection W0 h a k st Z sigma)
  (Slices : ClassicalBorderedSlices W0) (M : HuangBorderedModuliFamily.{u, v, w} G)
  (N : NativeBorderedFamilySource Slices M)

theorem measurable_faceOrbital_of_rawValue
    (f : ℝ → ℝ) (T : ℝ)
    (hRaw : @Measurable (TotalRepresentation (W0.typeData h (a + k) st).referencePeripheral Z) ℝ
      (borel (TotalRepresentation (W0.typeData h (a + k) st).referencePeripheral Z)) inferInstance
      (fun t => rawValue W0 h a k st Z sigma hSort d Slices M t f T)) :
    Measurable (faceOrbital W0 h a k st Z sigma hSort d Slices M N f T) := by
  let P₀ := (W0.typeData h (a + k) st).referencePeripheral
  let : MeasurableSpace (TotalRepresentation P₀ Z) := borel (TotalRepresentation P₀ Z)
  let : StandardBorelSpace (TotalRepresentation P₀ Z) := raw_fricke_standard_borel P₀ Z
  let : MeasurableSpace.CountablySeparated (TotalModuli P₀ Z) :=
    unmarked_fricke_countably_separated P₀ Z
  exact ((measurable_totalQuotientProjection P₀ Z).measurable_comp_iff_of_surjective
    (surjective_totalQuotientProjection P₀ Z)).mp hRaw

end WP.V5.AllFaceOrbital
