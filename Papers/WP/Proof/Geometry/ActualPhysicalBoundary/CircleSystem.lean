import Papers.WP.Proof.Critical.PantsClusterLoopTopology
import Papers.WP.Proof.Critical.ShortConfigurationRecordingLoopLength

noncomputable section
universe u v
open scoped Classical
namespace WP.V5.Stage1.PhysicalBoundary
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v})

theorem primitiveCircle_range (c : B.curves.Primitive) :
    Set.range (primitiveLoop B c).circleMap = B.curves.trace c := by
  rw [← primitiveLoop_trace B c]
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    induction z using Quot.ind with | _ t => exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨Quot.mk loopCircleEndpoint t, rfl⟩

/-- Every complete actual boundary catalogue has a genuinely complete
finite disjoint-circle boundary homeomorphism. The original primitive
period parametrization is retained exactly. -/
def boundaryCircleSystem (R : BoundaryRealization B) :
    (Fin B.boundaries × LoopCircle) ≃ₜ intrinsicBoundary B := by
  have hm : ∀ j z, (primitiveLoop B (R.curve j)).circleMap z ∈ intrinsicBoundary B := by
    intro j z
    rw [← R.cover]
    apply Set.mem_iUnion.mpr
    refine ⟨j, ?_⟩
    rw [← primitiveCircle_range B (R.curve j)]
    exact ⟨z, rfl⟩
  let f : Fin B.boundaries × LoopCircle → intrinsicBoundary B :=
    fun p => ⟨(primitiveLoop B (R.curve p.1)).circleMap p.2, hm p.1 p.2⟩
  have hcont : Continuous f := continuous_prod_of_discrete_left.mpr (fun j =>
    (primitiveLoop B (R.curve j)).circleMap.continuous.subtype_mk _)
  have hinj : Function.Injective f := by
    rintro ⟨i, z⟩ ⟨j, w⟩ he
    have hh := congrArg Subtype.val he
    by_cases hij : i = j
    · subst j
      exact Prod.ext rfl (WP.Critical.PantsCluster.simple_loop_circleMap_injective
        (primitiveLoop B (R.curve i)) (primitiveLoop_simple B (R.curve i) (R.simple i)) hh)
    · have hi : (primitiveLoop B (R.curve i)).circleMap z ∈ B.curves.trace (R.curve i) := by
        rw [← primitiveCircle_range B (R.curve i)]
        exact ⟨z, rfl⟩
      have hj : (primitiveLoop B (R.curve i)).circleMap z ∈ B.curves.trace (R.curve j) := by
        rw [← primitiveCircle_range B (R.curve j)]
        exact ⟨w, hh.symm⟩
      exact (Set.disjoint_left.mp (R.disjoint i j hij) hi hj).elim
  have hsurj : Function.Surjective f := by
    intro q
    have hq : q.val ∈ ⋃ j, B.curves.trace (R.curve j) := by
      simpa only [R.cover] using q.property
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    rw [← primitiveCircle_range B (R.curve j)] at hj
    obtain ⟨z, hz⟩ := hj
    exact ⟨(j, z), Subtype.ext hz⟩
  exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hcont hcont.isClosedMap

/-- Exactly one original primitive period, with the original boundary
index; no covering degree, phase or statistical identification is assumed. -/
theorem boundaryCircleSystem_period (R : BoundaryRealization B)
    (j : Fin B.boundaries) (t : unitInterval) :
    (boundaryCircleSystem B R (j, Quot.mk loopCircleEndpoint t)).val =
      (primitiveLoop B (R.curve j)).map t := rfl

end WP.V5.Stage1.PhysicalBoundary
