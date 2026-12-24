import Papers.WP.Proof.Geometry.ActualCoreLoopPrimitive.NativeAxis
import Papers.WP.Proof.Topology.ActualFiniteCutAmbientPrimitiveProjection

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreLoopPrimitive
open Set WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open FiniteCut FiniteCut.IntrinsicBoundary
open WP.Critical.ShortConfiguration

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "K" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z

/-- A literal native loop representing ONE actual ambient primitive
produces the actual native class, with the SAME ambient primitive image.
The loop's homotopy is retained in the actual complete subgroup quotient. -/
theorem exists_cut_class_of_ambient_loop (f : ClosedLoop (OrbitSurface K))
    (u : PrimitiveAxis (DeckGroup Δ) univ)
    (hhom : (ClosedLoop.postcompose f (SubgroupLoops.inclusion K Δ (pieceGroup_le Δ F z))).UnorientedFreelyHomotopic
      (FreeLoops.primitiveLoop Δ u)) :
    ∃ c : Classes.Primitive K,
      ambientPrimitiveImage Δ F z hz hs hd c = Classes.classOf Δ u ∧
      ∃ v : PrimitiveAxis (DeckGroup K) C,
        Classes.classOf K (forgetAxis K C v) = c ∧
        f.FreelyHomotopic (FreeLoops.primitiveLoop K (forgetAxis K C v)) := by
  obtain ⟨v, hv, hr⟩ := exists_native_primitive_loop_in_domain K Δ (pieceGroup_le Δ F z)
    C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
    (pieceDomain_geodesicallyConvex Δ F z) ⟨z, subset_closure (mem_cutComponent Δ F z hz)⟩ f u hhom
  refine ⟨Classes.classOf K (forgetAxis K C v), ?_, v, rfl, hv⟩
  rw [ambientPrimitiveImage_class]
  apply (Classes.class_eq_iff Δ _ u).mpr
  apply Classes.relation_symm Δ
  obtain ⟨b, hb | hb⟩ := hr
  · refine ⟨deckEquiv Δ b, Or.inl ?_⟩
    rw [promoteCutAxis_deck]
    change deckEquiv Δ (Subgroup.inclusion (pieceGroup_le Δ F z) ((deckEquiv K).symm v.deck)) = _
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using congrArg (deckEquiv Δ) hb
  · refine ⟨deckEquiv Δ b, Or.inr ?_⟩
    rw [promoteCutAxis_deck]
    change deckEquiv Δ (Subgroup.inclusion (pieceGroup_le Δ F z) ((deckEquiv K).symm v.deck)) = _
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using congrArg (deckEquiv Δ) hb

/-- EVERY genuine native primitive boundary class has a unique original
formal physical slot. Ambient primitive images may still repeat. -/
theorem exists_unique_physical_boundary_slot (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (c : BoundaryPrimitiveClass K C) :
    ∃! j : Fin (OriginalBD.borderedGeometry Δ F z hz hf hs hd).boundaries,
      (boundaryRealization Δ F z hz hf hs hd).curve j = c.val := by
  let k := boundaryClassComponent K C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) c
  let j := (physicalIndex Δ F z hz hf hs hd).symm k
  have he : componentPrimitive Δ F z hz hs hd k = c := by
    apply boundaryClassComponent_injective K C (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    exact componentPrimitive_component Δ F z hz hs hd k
  have hj : (boundaryRealization Δ F z hz hf hs hd).curve j = c.val := by
    change (componentPrimitive Δ F z hz hs hd ((physicalIndex Δ F z hz hf hs hd) j)).val = c.val
    rw [(physicalIndex Δ F z hz hf hs hd).apply_symm_apply, he]
  exact ⟨j, hj, fun i hi => (boundaryRealization Δ F z hz hf hs hd).injective (hi.trans hj.symm)⟩

end WP.V5.Stage1.CoreLoopPrimitive
