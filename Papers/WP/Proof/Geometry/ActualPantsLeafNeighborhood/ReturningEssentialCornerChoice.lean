import Papers.WP.Proof.Critical.ShortConfigurationRecordingEssentialBoundary

/-! The old boundary walk straightens to the same original primitive.
A new essential returning frontier must be one of the two corner walks. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry

/-- Once the literal old-cuff walk is identified, an essential tightened
frontier distinct from it is one of the two labelled surgery corners. -/
theorem actual_essential_returning_frontier_uses_corner
    (B : BorderedGeometry.{0, 0}) (hcomplete : B.surface.domain = univ)
    (H : LoopStraighteningClassics B hcomplete)
    (N : EmbeddedNetwork.{0, 0} B.surface.Point) (D : NeighborhoodData N)
    (C : WP.External.FiniteCyclicIntervalGeometry.Classics)
    (e : Fin 3 ≃ D.rotation.BoundaryCycle N) (old b : B.curves.Primitive)
    (hOld : (primitiveLoop B old).UnorientedFreelyHomotopic (frontierCycle B N D C (e 0)))
    (hNew : b ≠ old) (hb : b ∈ essentialGeodesics B N D C hcomplete H) :
    ∃ (i : Fin 3) (hPos : (frontierCycle B N D C (e i)).PositiveHomotopyLength),
      i ≠ 0 ∧ straightenedLoop B hcomplete H (essentialFrontier B N D C)
        (essentialFrontier_simple B N D C) (essentialFrontier_positive B N D C)
        (⟨e i,hPos⟩ : EssentialCycle B N D C) = b := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
  obtain ⟨i,hi⟩ := e.surjective j.val
  have hPos : (frontierCycle B N D C (e i)).PositiveHomotopyLength := hi.symm ▸ j.property
  let k : EssentialCycle B N D C := ⟨e i,hPos⟩
  have hK : k = j := Subtype.ext hi
  rw [← hK] at hj
  refine ⟨i,hPos,?_,hj⟩
  intro he
  have hClass := straightenedLoop_class B hcomplete H (essentialFrontier B N D C)
    (essentialFrontier_simple B N D C) (essentialFrontier_positive B N D C) k
  rw [hj] at hClass
  change (primitiveLoop B b).UnorientedFreelyHomotopic (frontierCycle B N D C (e i)) at hClass
  rw [he] at hClass
  exact hNew ((H.class_eq b old).mp
    (ClosedLoop.unoriented_trans hClass (ClosedLoop.unoriented_symm hOld)))

end WP.V5.Stage1.LeafNeighborhood
