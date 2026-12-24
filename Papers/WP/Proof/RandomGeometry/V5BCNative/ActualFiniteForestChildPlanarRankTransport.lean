import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteForestChildPlanarRank

/-! Patch-chart rotation preserves the complete local red-leaf address
of the real child at each transported black port. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteAnySidePriorProposal NativeTVApplication
open WP.V5.Brownian.BC.Geometry FiniteForestGeometry

private theorem castPlanarChildLeaf {A B : FiniteTree} (h : A = B)
    (i : LeafNodeIndex A.1) :
    castRealChildVertex (congrArg (Sum.inl : FiniteTree → Code) h)
      (actualChildPlanarLeafEquiv A i).val =
      (actualChildPlanarLeafEquiv B (cast (congrArg (fun t : FiniteTree =>
        LeafNodeIndex t.1) h) i)).val := by
  subst B
  rfl

set_option maxHeartbeats 3500000 in
-- The equality contains the dependent real vertex on both transported black slots.
set_option maxRecDepth 4500 in
/-- The global forest rank attached to an actual local planar leaf is
transported to the same local leaf under the true patch successor. -/
theorem successorForestChildPlanarRank (d : FiniteForestSeed) (p : BlackPort d.1)
    (i : LeafNodeIndex (d.2.2 p).1) :
    let q := successorBlackPortEquiv d.1 p
    let h : d.2.2 p = (successorFiniteForest d).2.2 q :=
      (successorForestChildren_apply d.1 d.2.2 p).symm
    let j := cast (congrArg (fun t : FiniteTree => LeafNodeIndex t.1) h) i
    successorPhysicalLeafRank d
      (forestChildPhysicalRankEquiv d p (actualChildPlanarLeafEquiv (d.2.2 p) i)).val =
      (forestChildPhysicalRankEquiv (successorFiniteForest d) q
        (actualChildPlanarLeafEquiv ((successorFiniteForest d).2.2 q) j)).val := by
  intro q h j
  let u := actualChildPlanarLeafEquiv (d.2.2 p) i
  let v := actualChildPlanarLeafEquiv ((successorFiniteForest d).2.2 q) j
  let k := (forestChildPhysicalRankEquiv d p u).val
  let k' := (forestChildPhysicalRankEquiv (successorFiniteForest d) q v).val
  let d' := successorFiniteForest d
  change successorPhysicalLeafRank d k = k'
  apply (forestPhysicalLeafEquiv d').injective
  apply Subtype.ext
  change (forestPhysicalLeafAtRank d' (successorPhysicalLeafRank d k)).val =
    (forestPhysicalLeafAtRank d' k').val
  have hNext := congrArg Subtype.val (successorPhysicalLeafRank_physical d k)
  have hu := forestChildPhysicalRankEquiv_vertex d p u
  have hv := forestChildPhysicalRankEquiv_vertex d' q v
  have hMove := successorForestVertex_inr d p u.val
  have he : castRealChildVertex (successorChild_code d p) u.val = v.val :=
    castPlanarChildLeaf h i
  let put (a : RealChildVertex ((finiteGraftedData d').children q)) :
      GraftVertex (finiteGraftedData d') := .inr ⟨q,a⟩
  have hMapped := congrArg (successorForestVertex d) hu
  exact hNext.trans (hMapped.trans (hMove.trans ((congrArg put he).trans hv.symm)))

end WP.V5.Brownian.BC.FiniteForestCoding
