import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Simplicity
import Papers.WP.Proof.Geometry.ActualEvenPrimitiveLengthTrace
import Papers.WP.Proof.Geometry.ActualEvenPointMaps

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreDoubleSeam
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge WP.External.HyperbolicPacking

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
  (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)

/-- The literal image of the complete native physical-boundary catalogue
in the SAME actual even double. -/
def seamClasses (hB : IsCompact (boundary Γ C)) : Finset (Classes.Primitive (wallEvenSL Γ C o ho)) :=
  (CompactCoreBoundary.boundaryClasses Γ C hi hc hgeo hB).image
    (promotePrimitiveClass Γ C hi hc hconv hgeo o ho)

theorem mem_seamClasses (hB : IsCompact (boundary Γ C))
    (d : Classes.Primitive (wallEvenSL Γ C o ho)) :
    d ∈ seamClasses Γ C hi hc hconv hgeo o ho hB ↔
      ∃ c ∈ CompactCoreBoundary.boundaryClasses Γ C hi hc hgeo hB,
        promotePrimitiveClass Γ C hi hc hconv hgeo o ho c = d := by
  exact Finset.mem_image

include hi hc hconv hgeo in
/-- The actual double inclusion preserves the exact integer-period fibers
of every native raw boundary primitive axis. -/
theorem promoted_boundary_axis_congruence
    (u : PrimitiveAxis (DeckGroup Γ) univ) (hu : range u.axis ⊆ frontier C)
    (s t : ℝ)
    (he : OrbitSurface.projection (wallEvenSL Γ C o ho) (u.axis s) =
      OrbitSurface.projection (wallEvenSL Γ C o ho) (u.axis t)) :
    ∃ n : ℤ, t = s + n * u.period := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let x : C := ⟨u.axis s, hc.frontier_subset (hu (mem_range_self s))⟩
  let y : C := ⟨u.axis t, hc.frontier_subset (hu (mem_range_self t))⟩
  have hL : Function.Injective (wallLeftMap Γ C o ho) :=
    (wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo 1 (wallGeneratedGroup Γ C o ho).one_mem).injective
  have hxy : restrictedProjection Γ C x = restrictedProjection Γ C y := by
    apply hL
    rw [wallLeftMap_restricted, wallLeftMap_restricted]
    exact he
  exact CompactCoreBoundary.boundary_axis_congruence Γ C hi hgeo u hu s t
    (congrArg Subtype.val hxy)

/-- The actual chosen representative of each promoted boundary CLASS is
simple on its FULL half-open physical period, not only the chosen raw axis. -/
theorem promoted_boundary_class_injOn (c : BoundaryPrimitiveClass Γ C) :
    Set.InjOn (OrbitSurface.projection (wallEvenSL Γ C o ho) ∘
      (Classes.representative (wallEvenSL Γ C o ho)
        (promotePrimitiveClass Γ C hi hc hconv hgeo o ho c.val)).axis)
      (Ico 0 (Classes.length (wallEvenSL Γ C o ho)
        (promotePrimitiveClass Γ C hi hc hconv hgeo o ho c.val))) := by
  let E := wallEvenSL Γ C o ho
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let u := Classes.representative Γ c.val
  let v := promoteClosedCutAxis Γ C hi hc hconv hgeo o ho u
  have hu : range u.axis ⊆ frontier C := by
    intro x hx
    rw [← preimage_frontier Γ C hi]
    exact c.property ⟨x, hx, rfl⟩
  have hv : Classes.classOf E v = promotePrimitiveClass Γ C hi hc hconv hgeo o ho c.val := by
    rw [← promotePrimitiveClass_classOf, Classes.class_representative]
  have hrel : conjugateOrInverse v.deck
      (Classes.representative E (promotePrimitiveClass Γ C hi hc hconv hgeo o ho c.val)).deck :=
    (Classes.class_eq_iff E _ _).mp (hv.trans (Classes.class_representative E _).symm)
  apply FreeLoops.injOn_Ico_of_period_congruence _ _ (Classes.length_pos E _)
  apply FreeLoops.primitiveAxis_congruence_of_relation E v _ hrel
  exact promoted_boundary_axis_congruence Γ C hi hc hconv hgeo o ho u hu

/-- Every member of the actual finite seam catalogue satisfies the exact
simple-cut hypothesis expected by the existing finite-cut factories. -/
theorem seamClasses_simple (hB : IsCompact (boundary Γ C))
    (d : Classes.Primitive (wallEvenSL Γ C o ho)) (hd : d ∈ seamClasses Γ C hi hc hconv hgeo o ho hB) :
    Set.InjOn (OrbitSurface.projection (wallEvenSL Γ C o ho) ∘
      (Classes.representative (wallEvenSL Γ C o ho) d).axis)
      (Ico 0 (Classes.length (wallEvenSL Γ C o ho) d)) := by
  obtain ⟨c, hcB, rfl⟩ := (mem_seamClasses Γ C hi hc hconv hgeo o ho hB d).mp hd
  exact promoted_boundary_class_injOn Γ C hi hc hconv hgeo o ho
    ⟨c, (CompactCoreBoundary.mem_boundaryClasses Γ C hi hc hgeo hB c).mp hcB⟩

end WP.V5.Stage1.CoreDoubleSeam
