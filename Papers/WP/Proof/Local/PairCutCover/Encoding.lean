import Papers.WP.Proof.Local.PairCutCover.Bounds

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
namespace WP.V5.Stage1.PairCutCover
open WP.External WP.Critical WP.V5.Stage1.RootedCutCover
open scoped Classical BigOperators

/-- The original individual root cap transports through a TRUE complete
skeleton realization. No genus/cusp identification is assumed. -/
theorem realized_pair_cap {n r M : ℕ} (D : MulticurveCutData n r)
    (roots : Fin 2→Fin D.components) (he : Eligible D M roots)
    (R : (rawSkeleton D).Realization D) (i : Fin 2) :
    2*R.genus (R.vertices (roots i))+
      ((rawSkeleton D).degree (R.vertices (roots i))+cutCuspHistogram R.cusps (R.vertices (roots i)))≤M+2 :=by
  have hg:R.genus (R.vertices (roots i))=D.genus (roots i):=R.isomorphism.genus_eq _
  have hb:((rawSkeleton D).cutData R.genus R.cusps).boundaryCount (R.vertices (roots i))=
      D.boundaryCount (roots i):=(R.isomorphism.boundaryCount_eq _).symm
  have hc:2*R.genus (R.vertices (roots i))+
      ((rawSkeleton D).cutData R.genus R.cusps).boundaryCount (R.vertices (roots i))≤M+2 :=by
    rw [hg,hb]
    exact he.2.1 i
  rw [CutSkeleton.boundaryCount_cuspHistogram] at hc
  simpa only [add_comm] using hc

/-- Every entry is original ordered incidence/root data, evaluated in the
same realization later chosen by the ORIGINAL orbit allocation. -/
def encode {n r M : ℕ} (D : MulticurveCutData n r)
    (roots : Fin 2→Fin D.components) (he : Eligible D M roots)
    (hc : D.ConnectedWithin Finset.univ) (R : (rawSkeleton D).Realization D) : PairTemplate r M :=by
  have hq:=eligible_component_bound D roots he hc
  have hcap:=realized_pair_cap D roots he R
  exact ⟨⟨D.components,by omega⟩,D.edgeVertex,(fun i=>R.vertices (roots i)),
    (fun i=>⟨R.genus (R.vertices (roots i)),by have hh:=hcap i;omega⟩),
    (fun i=>⟨cutCuspHistogram R.cusps (R.vertices (roots i)),by have hh:=hcap i;omega⟩)⟩

/-- Source validity is internally proved, not stored as a result premise.
The two actual roots stay ordered/distinct under every true realization. -/
theorem encode_valid {n r M : ℕ} (D : MulticurveCutData n r)
    (roots : Fin 2→Fin D.components) (he : Eligible D M roots)
    (hc : D.ConnectedWithin Finset.univ) (R : (rawSkeleton D).Realization D)
    (hs : ∀v,WP.Stable (D.genus v) (D.boundaryCount v)) :
    (encode D roots he hc R).Valid :=by
  change (rawSkeleton D).Connected ∧ Function.Injective (fun i=>R.vertices (roots i)) ∧
    (∀e : Fin r,∃b : Fin 2,∃i : Fin 2,(rawSkeleton D).edgeVertex (e,b)=R.vertices (roots i)) ∧
    (∀i,WP.Stable (R.genus (R.vertices (roots i)))
      ((rawSkeleton D).degree (R.vertices (roots i))+cutCuspHistogram R.cusps (R.vertices (roots i)))) ∧
    ∀i,2*R.genus (R.vertices (roots i))+
      ((rawSkeleton D).degree (R.vertices (roots i))+cutCuspHistogram R.cusps (R.vertices (roots i)))≤M+2
  refine ⟨hc,R.vertices.injective.comp he.1,?_,?_,realized_pair_cap D roots he R⟩
  · intro e
    obtain ⟨b,i,hbi⟩:=he.2.2 e
    exact ⟨if R.flip e then b.rev else b,i,(R.edge_eq e b).symm.trans (congrArg R.vertices hbi)⟩
  · intro i
    have ht:=R.stable hs (R.vertices (roots i))
    rw [CutSkeleton.boundaryCount_cuspHistogram] at ht
    simpa only [add_comm] using ht

end WP.V5.Stage1.PairCutCover
