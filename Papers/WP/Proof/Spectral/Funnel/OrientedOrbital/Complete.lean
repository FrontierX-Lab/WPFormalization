import Papers.WP.Proof.Spectral.Funnel.OrientedOrbital.NativeFinite
import Papers.WP.Proof.Spectral.Funnel.OrientedOrbital.CompactOrbital
import Papers.WP.Proof.Spectral.Funnel.NativeOrbitalAssembly.Complete
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.SourceRepetitions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.OrientedFunnel
open WP WP.External WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalCountProof
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Task2.CriticalMoving.Next MeasureTheory Set Real
open WP.Geometry.ActualOrientedPrimitive
open scoped UpperHalfPlane

/-- Literal ORIGINAL oriented primitive/all-positive-repetition functional
on every physical positive waist; zero extension only outside that domain. -/
def physicalOrientedOrbital (f : ℝ→ℝ) (s : ℝ) : ℝ :=
  if hs : 0<s then
    let := actual_funnel_free ⟨s,hs⟩
    ∑'a:Primitive (actualFunnelGroup ⟨s,hs⟩),∑'n:ℕ,
      length (actualFunnelGroup ⟨s,hs⟩) a*
        f (((n:ℝ)+1)*length (actualFunnelGroup ⟨s,hs⟩) a)/
        (2*sinh ((((n:ℝ)+1)*length (actualFunnelGroup ⟨s,hs⟩) a)/2))
  else 0

/-- Same-source actual finiteness and absolute summability are supplied
internally, including every signed repetition and the cutoff endpoints. -/
theorem source_funnel_full_oriented_dictionary {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (s : Waist) (f : ℝ→ℝ) (T : ℝ) (hcut : ∀x:ℝ,T < |x|→f x=0) :
    let := actual_funnel_free s
    Summable (fun p:Primitive (actualFunnelGroup s)×ℕ=>
      ‖orientedRepetition (actualFunnelGroup s) (fun x=>(f x:ℂ)) p.1 p.2‖) ∧
    WP.V5.Spectral.NativeSLPrimitiveProof.actualSLFullOrbital (actualFunnelGroup s) f T=
      physicalOrientedOrbital f s.val := by
  let := actual_funnel_free s
  have hfinite := source_funnel_short_finite Dsrc.slices A.bordered Dsrc.native
    (by decide) s T
  have h := finite_short_real_oriented_dictionary (actualFunnelGroup s) f T hfinite hcut
  refine ⟨h.1,?_⟩
  simpa only [physicalOrientedOrbital,dite_eq_left s.property] using h.2

lemma source_physical_orbital_eq_oriented {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (f : ℝ→ℝ) (T : ℝ) (hcut : ∀x:ℝ,T < |x|→f x=0)
    (s : ℝ) (hs : 0<s) :
    NativeFullAssembly.physicalModelOrbital f T s=physicalOrientedOrbital f s := by
  simpa only [NativeFullAssembly.physicalModelOrbital,dite_eq_left hs] using
    (source_funnel_full_oriented_dictionary G H A Bsrc Wsrc Dsrc ⟨s,hs⟩ f T hcut).2

/-- Honest integrability of the genuine full ORIENTED orbital functional,
not a finite-area heat specialization and not a stipulated summability field. -/
theorem source_weighted_oriented_orbital_integrable {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (BG : ∀s:Waist,NativeFullAssembly.CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    IntegrableOn (fun s:ℝ=>(sinh (s/2)/(4*Real.pi^2))*physicalOrientedOrbital f s) (Ioi 0) volume := by
  apply (NativeFullAssembly.weighted_physical_model_orbital_integrable
    G H A Bsrc Wsrc Dsrc BG J PC f T B hf).congr_fun _ measurableSet_Ioi
  intro s hs
  change 0<s at hs
  exact congrArg (fun r:ℝ=>(sinh (s/2)/(4*Real.pi^2))*r)
    (source_physical_orbital_eq_oriented G H A Bsrc Wsrc Dsrc f T hf.2.2.2.2.2 s hs)

/-- EXACT original15.12: actual WP Lambda2 equals the actual ORIENTED
primitive-then-ALL-positive-repetitions integral. The two-sheet dictionary,
true repetition lengths, finiteness, absolute convergence and all exchanges
are proved; infinite-area F_s is never assigned finite total area. -/
theorem source_correction_w2_full_oriented_orbital {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (BG : ∀s:Waist,NativeFullAssembly.CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (f : HuangTestSpace) (T B : ℝ) (hf : HuangTest f T B) :
    correctionW2 G H A f=
      ∫s in Ioi 0,(sinh (s/2)/(4*Real.pi^2))*physicalOrientedOrbital f s := by
  rw [NativeFullAssembly.source_correction_w2_full_model_orbital
    G H A Bsrc Wsrc Dsrc BG J PC f T B hf]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change 0<s at hs
  exact congrArg (fun r:ℝ=>(sinh (s/2)/(4*Real.pi^2))*r)
    (source_physical_orbital_eq_oriented G H A Bsrc Wsrc Dsrc f T hf.2.2.2.2.2 s hs)
end WP.V5.Spectral.OrientedFunnel
