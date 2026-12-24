import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.Connectivity
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFiniteCompletion.Finite

/-! Finiteness of the actual region obtained by pruning at a spine edge. -/
noncomputable section
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot FirstCut HeadBlob StarPrefixCarrier StarFiniteCompletion
open FiniteChainCompletion
open WP.V5.Brownian.BC.Geometry

private theorem finite_real_child (t : FiniteTree) : Finite (RealChildVertex (finiteChildCode t)) :=
  by
    let : Fintype (Vertex (finiteChildCode t)) := actualFiniteVertex_fintype t
    exact Finite.of_injective Subtype.val Subtype.val_injective

/-- At every original spine edge the retained region consists of finitely many
real triangles, including the whole root patch and every finite other child. -/
theorem infiniteStar_finite_before_spine_edge (d : InfiniteStarSeed) (k : ℕ) :
    {v : GraftVertex (infiniteGraftedData d) |
      ¬ActiveBelow d (infiniteChildCode d.2.2.2.2)
        (spinePath (halfSpineGeometry d.2.2.2.2) k) v}.Finite := by
  let w := halfSpineGeometry d.2.2.2.2
  let t := completion w k
  let (j : OtherPort d.1 d.2.2.1) :
      Finite (RealChildVertex (finiteChildCode (d.2.2.2.1 j))) :=
    finite_real_child (d.2.2.2.1 j)
  let : Finite (RealChildVertex (finiteChildCode t)) := finite_real_child t
  let : Finite (ChildRegion (finiteChildCode t) (spinePath w k)) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let e := (carrierEquiv d t k .nil (actual_completion_decode w k)).trans
    (actualCommonRegionEquiv d (infiniteChildCode d.2.2.2.2) (spinePath w k))
  change Set.Finite {v : GraftVertex (starData d (infiniteChildCode d.2.2.2.2)) |
    ¬ActiveBelow d (infiniteChildCode d.2.2.2.2) (spinePath w k) v}
  exact @Set.toFinite _ _ (Finite.of_equiv _ e)

end WP.V5.Brownian.BC.GraftDeterministic
