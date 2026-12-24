import Papers.WP.Proof.Spectral.Funnel.NativeOrbitalAssembly.Mean
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalQuadraticWaist.FunnelTarget
import Papers.WP.Proof.Spectral.Huang.NativeWaistIntegrability.LiteralWaistWeightedIntegrability

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
universe u v w
namespace WP.V5.Spectral.NativeFullAssembly
open WP WP.External WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral.NativeQuadraticWaistProof WP.V5.Spectral.OrbitalQuadraticNativeProof
open WP.V5.Spectral.NativeSLPrimitiveProof WP.V5.Spectral.NativeWaistIntegrabilityProof
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Task2.CriticalMoving.Next MeasureTheory Set Real

/-- Zero extension solely outside the physical s>0 parameter domain. It does
not assert that the thrice-punctured s=0 limit has zero orbital functional. -/
def physicalModelOrbital (f : ℝ→ℝ) (T s : ℝ) : ℝ :=
  if h:0<s then actualSLFullOrbital (actualFunnelGroup ⟨s,h⟩) f T else 0

/-- The old TYPE-only dictionary is proved under explicitly retained ordinary
core-geodesic background. This theorem is NOT TYPE-equal to a B/W/D-only
inhabitant and does not assert construction of the background instances. -/
theorem native_funnel_orbital_dictionary_of_core_background {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (BG : ∀s:Waist,CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) :
    NormalQuadraticWaist.nativeFunnelOrbitalIdentificationTarget G H A Bsrc Wsrc Dsrc := by
  intro s f T B hf
  exact source_native_waist_filling_integral_eq_model G H A Bsrc Wsrc Dsrc BG J PC
    (by decide) s f T hf.2.2.2.2.2

/-- Honest absolute integrability of the actual full F_s orbital functional,
proved before using its integral as the first-correction identity. -/
theorem weighted_physical_model_orbital_integrable {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (BG : ∀s:Waist,CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    IntegrableOn (fun s:ℝ=>(sinh (s/2)/(4*Real.pi^2))*physicalModelOrbital f T s) (Ioi 0) volume := by
  have hw := weighted_literal_waist_integrable G f T B hf
  have hn : IntegrableOn (fun s:ℝ=>(sinh (s/2)/(4*Real.pi^2))*
      nativeTwoCuspFilling G A (by decide) f T s) (Ioi 0) volume :=
    (NormalQuadraticWaist.weighted_native_filling_integrable G H A Bsrc Wsrc Dsrc
    (by decide) f T B hf).integrableOn
  apply (hw.add hn).congr_fun _ measurableSet_Ioi
  intro s hs
  change 0<s at hs
  change sinh (s/2)/(4*Real.pi^2)*literalWaistRepetitions f s+
    sinh (s/2)/(4*Real.pi^2)*nativeTwoCuspFilling G A (by decide) f T s=
      sinh (s/2)/(4*Real.pi^2)*physicalModelOrbital f T s
  rw [←mul_add]
  have h := source_native_waist_filling_integral_eq_model G H A Bsrc Wsrc Dsrc BG J PC
    (by decide) ⟨s,hs⟩ f T hf.2.2.2.2.2
  change literalWaistRepetitions f s+nativeTwoCuspFilling G A (by decide) f T s=_ at h
  rw [h,physicalModelOrbital,dite_eq_left hs]

/-- Exact paper Lambda2/full-F_s identity on the same normal WP source. The
native/waist partition, primitive dictionaries, actual WP mass and integral
finiteness are proved; no exceptional-measure identification is assumed. -/
theorem source_correction_w2_full_model_orbital {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (BG : ∀s:Waist,CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (f : HuangTestSpace) (T B : ℝ) (hf : HuangTest f T B) :
    correctionW2 G H A f=
      ∫s in Ioi 0,(sinh (s/2)/(4*Real.pi^2))*physicalModelOrbital f T s := by
  rw [NormalQuadraticWaist.source_correction_w2_single_native_waist_integral
    G H A Bsrc Wsrc Dsrc 1 le_rfl f T B hf]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change 0<s at hs
  have h := source_native_waist_filling_integral_eq_model G H A Bsrc Wsrc Dsrc BG J PC
    (by decide) ⟨s,hs⟩ f T hf.2.2.2.2.2
  change literalWaistRepetitions f s+nativeTwoCuspFilling G A (by decide) f T s=_ at h
  change sinh (s/2)/(4*Real.pi^2)*(literalWaistRepetitions f s+
    nativeTwoCuspFilling G A (by decide) f T s)=
      sinh (s/2)/(4*Real.pi^2)*physicalModelOrbital f T s
  exact congrArg (fun a=>sinh (s/2)/(4*Real.pi^2)*a)
    (h.trans (by simp only [physicalModelOrbital,dite_eq_left hs]))

end WP.V5.Spectral.NativeFullAssembly
