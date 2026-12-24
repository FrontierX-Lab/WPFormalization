import Papers.WP.Proof.Local.TwoRootFixedEdgeRigidity.Rigidity
import Papers.WP.Proof.Local.TwoRootSlots.Bounds

/-! Genuine original eligible two-root cuts have an exterior vertex; that
makes the fixed-edge rigidity applicable without a single-root star premise. -/
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
namespace WP.V5.Stage1.PairRigidity
open WP.External
variable {n r M : ℕ} (D : MulticurveCutData n r)
  (roots : Fin 2→Fin D.components) (he : PairCutCover.Eligible D M roots)
  (g : ℕ) (hEuler : (∑v : Fin D.components,D.genus v)+r+1=g+D.components)
  (hLarge : 2*(M+2)<g)

include he hEuler hLarge in
theorem eligible_pair_components_ge_three : 3≤D.components:=by
  obtain ⟨v,hv0,hv1,_⟩:=PairSlots.eligible_pair_outside_positive_genus D roots he g hEuler hLarge
  have h01 : roots 0≠roots 1:=fun hh=>(by decide : (0 : Fin 2)≠1) (he.1 hh)
  have hcard : ({roots 0,roots 1,v} : Finset (Fin D.components)).card=3:=by
    simp [h01,hv0.symm,hv1.symm]
  have h:=Finset.card_le_univ ({roots 0,roots 1,v} : Finset (Fin D.components))
  simpa only [hcard,Fintype.card_fin] using h

include he hEuler hLarge in
/-- EVERY vertex, and hence BOTH ordered roots, is fixed by the full
physical-edge automorphism. No allIncident star or root-fixing field. -/
theorem eligible_pair_automorphism_vertices_fixed (hc : D.ConnectedWithin Finset.univ)
    (I : D.Isomorphism D) (v : Fin D.components) : I.vertexEquiv v=v:=
  connected_three_vertices_fixed D hc (eligible_pair_components_ge_three D roots he g hEuler hLarge) I v

include he hEuler hLarge in
/-- A rooted-index conversion may use this exact normal fact without an
unproved factor2 or suppressing any permitted loop orientation choice. -/
theorem eligible_pair_automorphism_roots_fixed (hc : D.ConnectedWithin Finset.univ)
    (I : D.Isomorphism D) : ∀i : Fin 2,I.vertexEquiv (roots i)=roots i:=
  fun i=>eligible_pair_automorphism_vertices_fixed D roots he g hEuler hLarge hc I (roots i)

end WP.V5.Stage1.PairRigidity
