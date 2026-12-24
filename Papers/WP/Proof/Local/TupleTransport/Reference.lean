import Papers.WP.Proof.Local.TupleTransport.Sum
import Papers.WP.Proof.Local.RootClosed.Reference

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped Classical
namespace WP.V5.Local.TupleTransport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CosetUnfolding WP.V5.Local.SupportCosets WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FixedTuple
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- On the actual SAME reference subgroup, root closure is DISCHARGED by
the existing genuine geometric producer. The equivalence, literal coordinate
map, every frame-read test and original window compatibility are outputs.
No definition calls a deferred theorem to manufacture primitive certificates. -/
theorem reference_conjugated_primitive_tuple_equiv (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=Set.univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (SP : SupportingPieceClassics B hc) (s : SupportCluster B hc h W D)
    (j : ℕ) (g : Deck (sourceGroup B.surface h)) :
    ∃ e : PrimitiveDeckTuple (subgroupSurface (sourceGroup B.surface h)
        (referenceStabilizer B hc h W D SP s)) j ≃
      {a : PrimitiveDeckTuple (sourceGroup B.surface h) j // ∀ i,
        (g : PSL2)⁻¹*(a.val i : PSL2)*(g : PSL2) ∈
          subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)},
      (∀ a i, ((e a).val.val i : PSL2)=(g : PSL2)*(a.val i : PSL2)*(g : PSL2)⁻¹) ∧
      (∀ x a, readTuple (sourceGroup B.surface h) j x (e a).val=
        readTuple (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
          j ((g : PSL2)⁻¹*x) a) ∧
      (∀ R x a, x ∈ windowFrames (sourceGroup B.surface h) R j (e a).val ↔
        (g : PSL2)⁻¹*x ∈ windowFrames
          (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) R j a) := by
  let hRoot := RootClosed.reference_stabilizer_root_closed B hc h W D SP s
  let e := conjugatedSubgroupTupleEquiv (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s) hRoot j g
  refine ⟨e,?_,?_,?_⟩
  · intro a i
    rfl
  · intro x a
    exact read_conjugatedSubgroupTuple _ _ hRoot j g x a
  · intro R x a
    exact window_conjugatedSubgroupTuple _ _ hRoot R j g x a

end WP.V5.Local.TupleTransport
