import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestLocalData.Children

/-! SAME complete original/graft vertex equivalence, actual local angles,
ALL lambda scales and side centres. Neither edge nor metric law is assumed. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootForestLocalData
open Common VertexRoot P0RootProposal RootForestAddresses
open WP.V5.Brownian.BC.Geometry

theorem actual_root_angles_lambdas_centres (w : Spine 0) (d : RootInfiniteSeed)
    (hd : RootRepresents w d) (m : PatchRootMark d.1) :
    ∃ e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m),
      (∀ z : RootAddressCarrier d,
        (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z) ∧
      ∀ v : GraftVertex (rootGraftedData d m),
        vertexAngles (.inr w) (e.symm v)=
          Sum.elim (fun i => vertexAngles (VertexRoot.patchCode (rootGraftedData d m))
            (patchVertex (rootGraftedData d m) i))
            (fun q => vertexAngles ((rootGraftedData d m).children q.1) q.2.val) v ∧
        (∀ k : Fin 3,vertexLambdas (.inr w) (e.symm v) k=
          Sum.elim (fun i => vertexLambdas (VertexRoot.patchCode (rootGraftedData d m))
            (patchVertex (rootGraftedData d m) i) k)
            (fun q => incomingLambda (VertexRoot.patchCode (rootGraftedData d m))
              (blackStub (rootGraftedData d m) q.1)*
                vertexLambdas ((rootGraftedData d m).children q.1) q.2.val k) v) ∧
        ∀ k : Fin 3,vertexCentre (.inr w) (e.symm v) k=
          Sum.elim (fun i => vertexCentre (VertexRoot.patchCode (rootGraftedData d m))
            (patchVertex (rootGraftedData d m) i) k)
            (fun q => vertexCentre ((rootGraftedData d m).children q.1) q.2.val k) v := by
  obtain ⟨e,hAddr⟩ := actual_rootRepresents_graft_vertices w d hd m
  refine ⟨e,hAddr,?_⟩
  intro v
  cases v with
  | inl i =>
    have hv : (e.symm (Sum.inl i)).val=(patchInterior d i).val := hAddr (Sum.inl i)
    obtain ⟨ha,_,hLam,hC⟩ := actual_patch_data w d hd i (e.symm (Sum.inl i)) hv
    exact ⟨ha,hLam,hC⟩
  | inr q =>
    obtain ⟨j,v⟩ := q
    change RealChildVertex (rootChildrenCode d j) at v
    let p := (actualChildAddressEquiv (rootChildrenCode d j)).symm v
    have hpv : addressVertex (rootChildrenCode d j) p.val p.property=v.val :=
      congrArg Subtype.val ((actualChildAddressEquiv (rootChildrenCode d j)).apply_symm_apply v)
    have he : rootGraftCarrierEquiv d m (Sum.inr ⟨j,p⟩)=Sum.inr ⟨j,v⟩ := by
      exact congrArg (fun u : RealChildVertex (rootChildrenCode d j) =>
        (Sum.inr ⟨j,u⟩ : GraftVertex (rootGraftedData d m)))
          ((actualChildAddressEquiv (rootChildrenCode d j)).apply_symm_apply v)
    have hv := hAddr (Sum.inr ⟨j,p⟩)
    rw [he] at hv
    obtain ⟨ha,_,hLam,hC⟩ := actual_child_data w d hd j p (e.symm (Sum.inr ⟨j,v⟩)) hv
    refine ⟨?_,?_,?_⟩
    · change vertexAngles (.inr w) (e.symm (Sum.inr ⟨j,v⟩))=vertexAngles (rootChildrenCode d j) v.val
      simpa only [hpv] using ha
    · change ∀ k : Fin 3,vertexLambdas (.inr w) (e.symm (Sum.inr ⟨j,v⟩)) k=
        incomingLambda (P0RootProposal.patchCode d) (patchStub d j)*vertexLambdas (rootChildrenCode d j) v.val k
      simpa only [hpv] using hLam
    · change ∀ k : Fin 3,vertexCentre (.inr w) (e.symm (Sum.inr ⟨j,v⟩)) k=vertexCentre (rootChildrenCode d j) v.val k
      simpa only [hpv] using hC

end WP.V5.Brownian.BC.RootForestLocalData
