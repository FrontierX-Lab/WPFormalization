import Papers.WP.Proof.Spectral.Funnel.WaistFillingComplement.Classical
import Papers.WP.Proof.Spectral.Funnel.WaistFillingComplement.WaistSeries

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
attribute [local instance] _root_.Classical.propDecidable
universe u v
namespace WP.V5.Spectral.WaistComplement
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.PantsCluster
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.Critical.PantsCluster WP.V5.Local WP.V5.Local.Joint

/-- The actual waist does not fully fill. Only the explicitly approved fixed
standard-space topology fact is deferred; actual complement transport is OWN. -/
theorem actual_pants_waist_not_fullFilling_proved (B : BorderedGeometry.{u,v})
    (R : BoundaryRealization B) (hp : HasPantsTopology B) (hb : B.boundaries=1)
    (j : Fin B.boundaries) : ¬FullFilling B R (R.curve j) :=
  actual_pants_waist_not_fullFilling Classical.fixed_open_pants_pi1_noncyclic B R hp hb j

/-- Both directions on the same actual finite-ambient supporting piece. -/
theorem actual_pants_fullFilling_iff_nonwaist_proved
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface))
    (P : IntrinsicPiece B) (DP : IntrinsicRegionData B P) (BD : IntrinsicBoundaryData B P)
    (hp : HasPantsTopology P.model) (hb : P.model.boundaries=1)
    (BC : PrimitiveBoundaryClassics P.model P.boundary)
    (LS : BorderedLoopStraighteningClassics P.model P.boundary)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (PP : BorderedPeripheralClassics P.model P.boundary)
    (gamma : P.model.curves.Primitive) (j : Fin P.model.boundaries) :
    FullFilling P.model P.boundary gamma ↔ gamma≠P.boundary.curve j :=
  actual_pants_fullFilling_iff_nonwaist Classical.fixed_open_pants_pi1_noncyclic
    B hc l P DP BD hp hb BC LS J PC PP gamma j

/-- The precise source primitive partition, including the full infinite waist
repetition series and the canonical actual unfiltered native orbital. This
works for signed tests with the original physical cutoff, including T=0. -/
theorem actual_filling_plus_full_waist_eq_full_orbital
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface))
    (P : IntrinsicPiece B) (DP : IntrinsicRegionData B P) (BD : IntrinsicBoundaryData B P)
    (hp : HasPantsTopology P.model) (hb : P.model.boundaries=1)
    (BC : PrimitiveBoundaryClassics P.model P.boundary)
    (LS : BorderedLoopStraighteningClassics P.model P.boundary)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (PP : BorderedPeripheralClassics P.model P.boundary)
    (j : Fin P.model.boundaries) (f : ℝ→ℝ) (T : ℝ)
    (hcut : ∀x:ℝ,T < |x|→f x=0) :
    (∑gamma∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
      repeatedPrimitiveWeight P.model f T gamma)+
      (∑'k:ℕ,P.model.curves.length (P.boundary.curve j)*
        f (((k+1:ℕ):ℝ)*P.model.curves.length (P.boundary.curve j))/
        Real.sinh (((k+1:ℕ):ℝ)*P.model.curves.length (P.boundary.curve j)/2))=
      WP.V5.Spectral.NativeSLPrimitiveProof.nativeFullOrbital P.model.curves f T := by
  have hell : 0<P.model.curves.length (P.boundary.curve j) :=
    (P.model.curves.representative (P.boundary.curve j)).period_pos
  rw [waist_tsum_eq_repeatedOrbitalTerm f T (P.model.curves.length (P.boundary.curve j)) hell hcut]
  exact actual_filling_plus_waist_eq_full_orbital Classical.fixed_open_pants_pi1_noncyclic
    B hc l P DP BD hp hb BC LS J PC PP j f T

end WP.V5.Spectral.WaistComplement
