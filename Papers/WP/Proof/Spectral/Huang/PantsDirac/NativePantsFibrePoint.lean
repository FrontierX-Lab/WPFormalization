import Papers.WP.Proof.Spectral.Huang.PantsDirac.PantsWPDirac
import Papers.WP.Proof.Local.BorderedSource.NativeFamily
import Papers.WP.Proof.Spectral.Huang.NativeQuadraticWaist.NativeTwoCuspFilling

/-! The true native filling integral on a fixed labelled pair of pants reduces
to its one actual source point. No identification with F_s is assumed here. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory
namespace WP.V5.Spectral.PantsDiracProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc}
  {hs : WP.Stable 0 3} {S : ClassicalWPTypeSource B0 0 3 hs}

/-- Honest integrability for every real test, before simplifying any integral. -/
lemma native_pants_orbital_integrable (D : ClassicalBorderedTypeSource S)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (x : Fin 1→ℝ)
    (hx : ∀ i, 0 < x i) (f : ℝ→ℝ) (T : ℝ) :
    Integrable (fun X=>huangFillingOrbital (M.realize 0 2 1 hs x hx X) f T)
      (G.wpMeasure 0 3 (carrierBoundaryLengths 2 x)) :=
  pants_integrable D _ (carrier_lengths_nonnegative 2 x hx) _

/-- The SAME native fibre, not a free function, at its actual source point. -/
theorem native_pants_fibre_point (D : ClassicalBorderedTypeSource S)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (x : Fin 1→ℝ)
    (hx : ∀ i, 0 < x i) (f : ℝ→ℝ) (T : ℝ) :
    huangCarrierFibre G M 0 2 1 hs x f T=
      huangFillingOrbital (M.realize 0 2 1 hs x hx
        (pantsPoint D _ (carrier_lengths_nonnegative 2 x hx))) f T := by
  unfold huangCarrierFibre
  rw [dite_eq_left hx, NativeQuadraticWaistProof.actual_pants_volume G _
    (carrier_lengths_nonnegative 2 x hx), div_one]
  exact pants_integral D _ (carrier_lengths_nonnegative 2 x hx) _

/-- Positive physical waist specialization of the original W2 native fibre. -/
theorem native_two_cusp_filling_point (D : ClassicalBorderedTypeSource S)
    (C : HuangCarrierGeometry G H) (f : ℝ→ℝ) (T s : ℝ) (hs0 : 0 < s) :
    NativeQuadraticWaistProof.nativeTwoCuspFilling G C hs f T s=
      huangFillingOrbital (C.bordered.realize 0 2 1 hs (fun _:Fin 1=>s)
        (fun _=>hs0) (pantsPoint D _
          (carrier_lengths_nonnegative 2 (fun _:Fin 1=>s) (fun _=>hs0)))) f T :=
  native_pants_fibre_point D C.bordered _ (fun _=>hs0) f T

/-- The fibre equals the value at EVERY actual admissible marked pants
representative, through the very same source map and native M. This is the
entry point for a later concrete F_s representative; no such witness is
postulated by this theorem. -/
theorem native_pants_fibre_at_representation {W0 : ClassicalWPSource B0}
    (D : ClassicalBorderedSlices W0) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (x : Fin 1→ℝ) (hx : ∀ i, 0 < x i) (f : ℝ→ℝ) (T : ℝ)
    (rho : BorderedWP.MarkedRepresentation (W0.typeData 0 3 hs).referencePeripheral
      (carrierBoundaryLengths 2 x)) :
    huangCarrierFibre G M 0 2 1 hs x f T=
      huangFillingOrbital (nativeAt D M 0 2 1 hs x hx rho) f T := by
  rw [native_pants_fibre_point (D.typeSource 0 3 hs) M x hx f T]
  unfold nativeAt
  rw [eq_pantsPoint (D.typeSource 0 3 hs) _
    (carrier_lengths_nonnegative 2 x hx) (nativeSourcePoint D 0 2 1 hs x hx rho)]

end WP.V5.Spectral.PantsDiracProof
