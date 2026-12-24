import Papers.WP.Proof.Geometry.ActualEvenPrimitiveClasses

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open PrimitiveAxisBridge WP.External.HyperbolicPacking

/-- Original classes retain their original primitive period/length in the genuine even group. -/
theorem promotePrimitiveClass_length (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (c : Classes.Primitive Γ) :
    Classes.length (wallEvenSL Γ C o ho) (promotePrimitiveClass Γ C hi hc hconv hgeo o ho c) =
      Classes.length Γ c := by
  let E := wallEvenSL Γ C o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  have he : promotePrimitiveClass Γ C hi hc hconv hgeo o ho c =
      Classes.classOf E (promoteClosedCutAxis Γ C hi hc hconv hgeo o ho
        (Classes.representative Γ c)) := by
    rw [← promotePrimitiveClass_classOf]
    exact congrArg (promotePrimitiveClass Γ C hi hc hconv hgeo o ho)
      (Classes.class_representative Γ c).symm
  rw [he, Classes.length_classOf]
  rfl

/-- The ENTIRE target class trace is the true even-group projection of the SAME original axis. -/
theorem promotePrimitiveClass_whole_trace (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (c : Classes.Primitive Γ) :
    Classes.trace (wallEvenSL Γ C o ho) (promotePrimitiveClass Γ C hi hc hconv hgeo o ho c) =
      OrbitSurface.projection (wallEvenSL Γ C o ho) '' range (Classes.representative Γ c).axis := by
  let E := wallEvenSL Γ C o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  have he : promotePrimitiveClass Γ C hi hc hconv hgeo o ho c =
      Classes.classOf E (promoteClosedCutAxis Γ C hi hc hconv hgeo o ho
        (Classes.representative Γ c)) := by
    rw [← promotePrimitiveClass_classOf]
    exact congrArg (promotePrimitiveClass Γ C hi hc hconv hgeo o ho)
      (Classes.class_representative Γ c).symm
  rw [he, Classes.trace_classOf]
  rfl

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge WP.External.HyperbolicPacking
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- Normal data supplies actual primitive axes/classes in the SAME even SL group,
including all original closed-C physical boundary axes, before any finite-area/packing step. -/
theorem actual_cut_even_primitive_inclusion (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    ∃ ho : z ∈ interior (pieceDomain Δ F z),
      let C := pieceDomain Δ F z
      let Γ := pieceGroup Δ F z
      let E := wallEvenSL Γ C z ho
      let hi := pieceDomain_invariant Δ F z
      let hc := pieceDomain_closed Δ F z
      let hconv := pieceDomain_geodesicallyConvex Δ F z
      let hgeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
      let raw := promoteClosedCutAxis Γ C hi hc hconv hgeo z ho
      let classes := promotePrimitiveClass Γ C hi hc hconv hgeo z ho
      (∀ u : PrimitiveAxis (DeckGroup Γ) univ,
        (raw u).axis = u.axis ∧ (raw u).period = u.period ∧
        (raw u).deck = @deckEquiv E (wallEvenSL_free Γ C hi hc hconv hgeo z ho)
          (wallEvenSLInclusion Γ C z ho ((deckEquiv Γ).symm u.deck))) ∧
      (∀ u v : PrimitiveAxis (DeckGroup Γ) univ,
        conjugateOrInverse (raw u).deck (raw v).deck ↔ conjugateOrInverse u.deck v.deck) ∧
      Function.Injective classes ∧
      (∀ c : Classes.Primitive Γ, Classes.length E (classes c) = Classes.length Γ c) ∧
      (∀ c : Classes.Primitive Γ, Classes.trace E (classes c) =
        OrbitSurface.projection E '' range (Classes.representative Γ c).axis) := by
  have ho : z ∈ interior (pieceDomain Δ F z) := by
    rw [pieceDomain_interior_eq_component Δ F z hz]
    exact mem_cutComponent Δ F z hz
  have hi := pieceDomain_invariant Δ F z
  have hc := pieceDomain_closed Δ F z
  have hconv := pieceDomain_geodesicallyConvex Δ F z
  have hgeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  refine ⟨ho, promoteClosedCutAxis_data _ _ hi hc hconv hgeo z ho, ?_,
    promotePrimitiveClass_injective _ _ hi hc hconv hgeo z ho,
    promotePrimitiveClass_length _ _ hi hc hconv hgeo z ho,
    promotePrimitiveClass_whole_trace _ _ hi hc hconv hgeo z ho⟩
  intro u v
  exact ⟨promoteClosedCutAxis_relation_reflected _ _ hi hc hconv hgeo z ho u v,
    promoteClosedCutAxis_relation _ _ hi hc hconv hgeo z ho u v⟩

end WP.Geometry.HyperbolicModel.FiniteCut
