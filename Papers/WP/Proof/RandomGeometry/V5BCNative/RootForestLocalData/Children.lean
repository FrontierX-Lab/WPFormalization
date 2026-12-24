import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestLocalData.Patch
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootChildObservation.Lambdas

/-! ALL child data are read from the SAME actual source entry and full
stored suffix/tree. The entry scale is the actual patch-boundary lambda. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootForestLocalData
open Common VertexRoot P0RootProposal RootForestAddresses RootChildObservation
open WP.V5.Brownian.BC.Geometry

lemma actual_child_observation (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (j : BlackPort d.1) (p : List Bool) :
    (trace (.inr w) (rootPortPath d j++p)).map (fun q => (nodeAngles (.inr w) q.1,q.2))=
      ((trace (rootChildrenCode d j) p).map (fun q => (nodeAngles (rootChildrenCode d j) q.1,q.2))).map
        (fun q => (q.1,q.2+incomingLabel (P0RootProposal.patchCode d) (patchStub d j))) := by
  obtain ⟨a,L,ha,hL,hs⟩ := hd.2.2.2.2.2 j
  have hap : a=rootPortPath d j := by simp only [rootPortPath,ha,Option.getD_some]
  subst a
  by_cases hj : j=d.2.2.1
  · simp only [dite_eq_left hj] at hs
    obtain ⟨m,hm,ht⟩ := hs
    have h := actual_infinite_subtree_observation w (halfSpineGeometry d.2.2.2.2)
      (rootPortPath d j) m L hm (fun n => (ht n).symm) p
    simpa only [rootChildrenCode,dite_eq_left hj,infiniteChildCode,hL] using h
  · simp only [dite_eq_right hj] at hs
    obtain ⟨t,ht,hpack⟩ := hs
    have h := actual_finite_subtree_observation (.inr w) (rootPortPath d j) t L ht p
    rw [hpack] at h
    simpa only [rootChildrenCode,dite_eq_right hj,finiteChildCode,hL] using h

lemma actual_child_data (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (j : BlackPort d.1) (p : {p : List Bool // ValidAddress (rootChildrenCode d j) p})
    (u : Vertex (.inr w)) (hu : u.val=some (rootPortPath d j++p.val)) :
    vertexAngles (.inr w) u=vertexAngles (rootChildrenCode d j) (addressVertex _ p.val p.property) ∧
    incomingLabel (.inr w) u=
      incomingLabel (rootChildrenCode d j) (addressVertex _ p.val p.property)+
        incomingLabel (P0RootProposal.patchCode d) (patchStub d j) ∧
    (∀ k : Fin 3,vertexLambdas (.inr w) u k=
      incomingLambda (P0RootProposal.patchCode d) (patchStub d j)*
        vertexLambdas (rootChildrenCode d j) (addressVertex _ p.val p.property) k) ∧
    ∀ k : Fin 3,vertexCentre (.inr w) u k=
      vertexCentre (rootChildrenCode d j) (addressVertex _ p.val p.property) k := by
  have ho := actual_child_observation w d hd j p.val
  obtain ⟨hs,ha,hL⟩ := observation_vertices (.inr w) (rootChildrenCode d j) (rootPortPath d j) p.val
    (incomingLabel (P0RootProposal.patchCode d) (patchStub d j)) ho p.property
  obtain ⟨ht,_,hLam⟩ := vertex_lambdas_of_observation (.inr w) (rootChildrenCode d j)
    (rootPortPath d j) p.val (incomingLabel (P0RootProposal.patchCode d) (patchStub d j)) ho p.property
  have heu : u=addressVertex (.inr w) (rootPortPath d j++p.val) hs := Subtype.ext hu
  subst u
  have hLambda (k : Fin 3) :
      vertexLambdas (.inr w) (addressVertex (.inr w) (rootPortPath d j++p.val) hs) k=
      incomingLambda (P0RootProposal.patchCode d) (patchStub d j)*
        vertexLambdas (rootChildrenCode d j) (addressVertex _ p.val p.property) k := hLam k
  refine ⟨ha,hL,hLambda,?_⟩
  intro k
  exact centre_of_scaled_data (.inr w) (rootChildrenCode d j) _ _
    (incomingLambda (P0RootProposal.patchCode d) (patchStub d j)) (Real.exp_ne_zero _) ha hLambda k

end WP.V5.Brownian.BC.RootForestLocalData
