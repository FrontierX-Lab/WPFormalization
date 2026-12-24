import Papers.WP.Proof.Geometry.ActualDartMetric.LiftUniqueness

noncomputable section
set_option autoImplicit false
universe u w
open Set MeasureTheory
open scoped UpperHalfPlane ContDiff Interval
namespace WP.V5.Stage1.DartMetric
open WP.External.HyperbolicPacking WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint

/-- A genuine continuous lift of the SAME original dart has a canonical
smooth primitive-geodesic extension. Its physical speed, period and actual
dx/y flux are derived. The lift condition is literal projection equality,
not an assumed isometry or an area estimate. -/
theorem lifted_dart_has_physical_extension (S : QuotientSurface.{u})
    (hc : S.domain=univ) (l : SL2Lift (sourceDeck S))
    (N : EmbeddedNetwork.{u,w} S.Point) (a : N.Edge → PrimitiveAxis S.Γ S.domain)
    (hcurve : ∀ e t,N.curve e t=S.project ((a e).axis t))
    (d : NetworkDart N) (g : C(unitInterval,ℍ))
    (hproj : ∀ t,S.project (g t)=dartPoint N (d,t)) :
    ∃ b : S.Γ,
      (∀ t : unitInterval,g t=primitiveDartLift S N (fun e=>sourceConjugateAxis S (a e) b) d t) ∧
      (sourceConjugateAxis S (a d.1) b).period=(a d.1).period ∧
      ContDiff ℝ ∞ (fun t : ℝ => (primitiveDartLift S N (fun e=>sourceConjugateAxis S (a e) b) d t : ℂ)) ∧
      (∀ t : ℝ,‖deriv (fun u : ℝ => (primitiveDartLift S N (fun e=>sourceConjugateAxis S (a e) b) d u : ℂ)) t‖ /
        (primitiveDartLift S N (fun e=>sourceConjugateAxis S (a e) b) d t).im=N.finish d.1-N.start d.1) ∧
      |∫ t in (0 : ℝ)..1,
        (deriv (fun u : ℝ => (primitiveDartLift S N (fun e=>sourceConjugateAxis S (a e) b) d u : ℂ)) t).re /
          (primitiveDartLift S N (fun e=>sourceConjugateAxis S (a e) b) d t).im| ≤ N.finish d.1-N.start d.1 := by
  obtain ⟨b,hb⟩:=continuous_lifts_one_source_deck S hc l
    (fun t : unitInterval=>primitiveDartLift S N a d t) g
    (primitiveDartLift_continuous S N a d) g.continuous
    (fun t=>(primitiveDartLift_projects S N a hcurve d t).trans (hproj t).symm)
  obtain ⟨hs,hu⟩:=primitiveDartLift_smooth_speed S N (fun e=>sourceConjugateAxis S (a e) b) d
  exact ⟨b,hb,rfl,hs,hu,primitiveDartLift_horizontal_flux S N (fun e=>sourceConjugateAxis S (a e) b) d⟩

end WP.V5.Stage1.DartMetric
