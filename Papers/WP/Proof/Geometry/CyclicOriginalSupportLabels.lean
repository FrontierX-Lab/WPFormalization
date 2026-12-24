import Papers.WP.Proof.Geometry.CompactConvexOrderedPolygon

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Set

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

/-- Select an original active nonconstant support only AFTER the true faces have
been geometrically deduplicated. Distinct real cyclic sides have distinct selected indices. -/
theorem exists_cyclic_original_support_labels {ι : Type*} [Finite ι]
    (f : ι → ℂ →ᴬ[ℝ] ℝ) (hcompact : IsCompact (affineRegion f))
    (c : ℂ) (hc : c ∈ interior (affineRegion f)) :
    ∃ label : Fin (affineVertices f).card → ι, Function.Injective label ∧
      ∀ i, (f (label i)).contLinear ≠ 0 ∧
        affineContact f (label i) = segment ℝ (orderedAffineVertex f c hc i)
          (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) := by
  let := Fintype.ofFinite ι
  let label := fun i => trueFaceRep f (cyclicTrueFace f hcompact c hc i)
  refine ⟨label, ?_, ?_⟩
  · intro i j he
    apply cyclicTrueFace_injective f hcompact c hc
    apply Subtype.ext
    rw [← (trueFaceRep_spec f (cyclicTrueFace f hcompact c hc i)).2.2,
      ← (trueFaceRep_spec f (cyclicTrueFace f hcompact c hc j)).2.2]
    exact congrArg (affineContact f) he
  · intro i
    have h := trueFaceRep_spec f (cyclicTrueFace f hcompact c hc i)
    exact ⟨h.1, h.2.2.trans (cyclicTrueFace_spec f hcompact c hc i)⟩

end WP.Geometry.HyperbolicModel.ConvexDomain
