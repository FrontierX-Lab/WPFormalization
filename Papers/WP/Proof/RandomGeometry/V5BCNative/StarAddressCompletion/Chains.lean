import Papers.WP.Proof.RandomGeometry.V5BCNative.StarAddressCompletion.Address

/-! Every actual infinite full-star finite chain is reproduced in an
arbitrarily deep genuine finite star. Same full root/other trees/coordinates,
not an abstract decoder or a declared limiting geometry. -/
noncomputable section
namespace WP.V5.Brownian.BC.StarAddressCompletion
open Common VertexRoot FirstCut HeadBlob FiniteChainCompletion StarPrefixCarrier StarPrefixGluing StarFiniteCompletion
open WP.V5.Brownian.BC.Geometry

theorem actual_infinite_star_addressed_chain_completion (d : InfiniteStarSeed) (H n : ℕ)
    (p : Fin (n+1) → GraftRawPoint (infiniteGraftedData d)) :
    ∃ h : ℕ, ∃ q : Fin (n+1) → GraftRawPoint
      (starData d (finiteChildCode (completion (halfSpineGeometry d.2.2.2.2) h))),
      H≤h ∧ StrictAdmissible (Real.pi/2)
        (completion (halfSpineGeometry d.2.2.2.2) h).1
        (completion (halfSpineGeometry d.2.2.2.2) h).2 ∧
      (∀ i,(q i).2=(p i).2) ∧
      (∀ i,vertexAddress
        (starData d (finiteChildCode (completion (halfSpineGeometry d.2.2.2.2) h))) (q i).1=
          vertexAddress (infiniteGraftedData d) (p i).1) ∧
      (∀ i,localChildLabel
        (starData d (finiteChildCode (completion (halfSpineGeometry d.2.2.2.2) h))) (q i).1=
          localChildLabel (infiniteGraftedData d) (p i).1) ∧
      (∀ i k,graftLambdas
        (starData d (finiteChildCode (completion (halfSpineGeometry d.2.2.2.2) h))) (q i).1 k=
          graftLambdas (infiniteGraftedData d) (p i).1 k ∧
        RootForestGeometry.graftCentre
          (starData d (finiteChildCode (completion (halfSpineGeometry d.2.2.2.2) h))) (q i).1 k=
          RootForestGeometry.graftCentre (infiniteGraftedData d) (p i).1 k) ∧
      (∀ i,¬ActiveBelow d (finiteChildCode (completion (halfSpineGeometry d.2.2.2.2) h))
        (spinePath (halfSpineGeometry d.2.2.2.2) h) (q i).1) ∧
      (∑ i : Fin n,graftedLinkCost (infiniteGraftedData d) (p i.castSucc) (p i.succ))=
        ∑ i : Fin n,graftedLinkCost
          (starData d (finiteChildCode (completion (halfSpineGeometry d.2.2.2.2) h)))
          (q i.castSucc) (q i.succ) := by
  let w := halfSpineGeometry d.2.2.2.2
  let dep : Fin (n+1) → ℕ := fun i => vertexDepth (infiniteGraftedData d) (p i).1
  let h := H+Finset.univ.sup dep+1
  have hb (i : Fin (n+1)) : vertexDepth (infiniteGraftedData d) (p i).1<h := by
    have hh : dep i≤Finset.univ.sup dep := Finset.le_sup (Finset.mem_univ i)
    change dep i<h
    dsimp only [h]
    omega
  let v (i : Fin (n+1)) := (actualCommonRegionEquiv d (infiniteChildCode d.2.2.2.2) (spinePath w h)).symm
    ⟨(p i).1,actual_depth_excludes_active_tail d h (p i).1 (hb i)⟩
  have hv (i : Fin (n+1)) : embed d (infiniteChildCode d.2.2.2.2) (spinePath w h) (v i)=(p i).1 := by
    exact congrArg Subtype.val ((actualCommonRegionEquiv d (infiniteChildCode d.2.2.2.2)
      (spinePath w h)).apply_symm_apply _)
  let r (i : Fin (n+1)) : CommonRaw d (infiniteChildCode d.2.2.2.2) (spinePath w h) := (v i,(p i).2)
  let s (i : Fin (n+1)) := (rawEquiv d (completion w h) h .nil (actual_completion_decode w h)).symm (r i)
  let q (i : Fin (n+1)) := rawInclusion d (finiteChildCode (completion w h)) (spinePath w h) (s i)
  have hs (i : Fin (n+1)) : rawEquiv d (completion w h) h .nil (actual_completion_decode w h) (s i)=r i :=
    (rawEquiv d (completion w h) h .nil (actual_completion_decode w h)).apply_symm_apply _
  have hm (i : Fin (n+1)) : rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath w h)
      (rawEquiv d (completion w h) h .nil (actual_completion_decode w h) (s i))=p i := by
    rw [hs]
    exact Prod.ext (hv i) rfl
  refine ⟨h,q,by dsimp only [h];omega,actual_half_completion_strict d.2.2.2.2 h,fun _ => rfl,?_,?_,?_,?_,?_⟩
  · intro i
    have hi := congrArg Prod.fst (hm i)
    erw [←hi]
    exact actual_common_address d (completion w h) h .nil (actual_completion_decode w h) (s i).1
  · intro i
    have hi := congrArg Prod.fst (hm i)
    erw [←hi]
    exact actual_common_label d (completion w h) h .nil (actual_completion_decode w h) (s i).1
  · intro i k
    have hi := congrArg Prod.fst (hm i)
    erw [←hi]
    exact ⟨actual_common_lambdas d (completion w h) h .nil (actual_completion_decode w h) (s i).1 k,
      actual_common_centres d (completion w h) h .nil (actual_completion_decode w h) (s i).1 k⟩
  · intro i
    exact embed_not_below d (finiteChildCode (completion w h)) (spinePath w h) (s i).1
  · have hh := actual_common_star_chain_cost d (completion w h) h .nil (actual_completion_decode w h) n s
    calc
      _ = ∑ i : Fin n,graftedLinkCost (infiniteGraftedData d)
          (rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath w h)
            (rawEquiv d (completion w h) h .nil (actual_completion_decode w h) (s i.castSucc)))
          (rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath w h)
            (rawEquiv d (completion w h) h .nil (actual_completion_decode w h) (s i.succ))) :=
        Finset.sum_congr rfl fun i _ => congrArg₂ (graftedLinkCost (infiniteGraftedData d))
          (hm i.castSucc).symm (hm i.succ).symm
      _ = _ := hh.symm

end WP.V5.Brownian.BC.StarAddressCompletion
