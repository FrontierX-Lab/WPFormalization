import Papers.WP.Proof.Spectral.Funnel.NativeOrbitalAssembly.Pointwise
import Papers.WP.Proof.Spectral.Funnel.NativeOrbitalAssembly.PantsMeasure
import Papers.WP.Proof.Spectral.Huang.NativeQuadraticWaist.NativeTwoCuspFilling

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
universe u v w
namespace WP.V5.Spectral.NativeFullAssembly
open WP WP.External WP.V5.Spectral WP.V5.Spectral.NativeQuadraticWaistProof
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Spectral.NativeSLPrimitiveProof WP.V5.Task2.CriticalMoving.Next
open MeasureTheory Set

/-- Actual original0,2,1 WP fibre integration. Its mass1 is proved from the
actual V0,3 polynomial, and the pointwise primitive dictionary is proved on
the SAME original M.realize. No supplied mean or integrability bound occurs. -/
theorem source_native_waist_filling_integral_eq_model {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (BG : ∀s:Waist,CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (hs : Stable 0 (2+1)) (s : Waist) (f : ℝ→ℝ) (T : ℝ)
    (hcut : ∀a:ℝ,T < |a|→f a=0) :
    (∑'k:ℕ,s.val*f (((k+1:ℕ):ℝ)*s.val)/Real.sinh (((k+1:ℕ):ℝ)*s.val/2))+
      nativeTwoCuspFilling G A hs f T s.val=actualSLFullOrbital (actualFunnelGroup s) f T := by
  let x : Fin 1→ℝ := fun _=>s.val
  have hx : ∀i,0<x i := fun _=>s.property
  let L := carrierBoundaryLengths 2 x
  let O := actualSLFullOrbital (actualFunnelGroup s) f T
  let W := ∑'k:ℕ,s.val*f (((k+1:ℕ):ℝ)*s.val)/Real.sinh (((k+1:ℕ):ℝ)*s.val/2)
  have hpoint (X : G.Moduli 0 3 L) :
      huangFillingOrbital (A.bordered.realize 0 2 1 hs x hx X) f T=O-W := by
    have h := source_native_filling_plus_waist_eq_model Dsrc.slices A.bordered Dsrc.native
      BG J PC hs x hx X f T hcut
    change huangFillingOrbital (A.bordered.realize 0 2 1 hs x hx X) f T+W=O at h
    linarith
  have hmass : G.wpMeasure 0 3 L univ=1 :=
    pants_wp_measure_univ G L (carrier_lengths_nonnegative 2 x hx)
  have hInt : nativeTwoCuspFilling G A hs f T s.val=O-W := by
    rw [native_filling_eq_raw G A hs f T s.val s.property]
    calc
      _ = ∫_:G.Moduli 0 3 L,O-W ∂G.wpMeasure 0 3 L := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hpoint
      _ = O-W := by
        rw [integral_const]
        simp only [measureReal_def,hmass,ENNReal.toReal_one,one_smul]
  change W+nativeTwoCuspFilling G A hs f T s.val=O
  linarith

end WP.V5.Spectral.NativeFullAssembly
