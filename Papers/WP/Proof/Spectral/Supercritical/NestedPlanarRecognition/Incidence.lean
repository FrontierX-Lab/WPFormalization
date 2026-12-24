import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarRecognition.Sides

/-! Proper nested vertex sides force the literal outer/inner edge incidence.
No graph isomorphism or desired path identity is an extra input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.NestedPlanarRecognition
open WP.External WP.RandomGeometry WP.Critical Finset
open scoped Classical
variable {n:ℕ}(D:MulticurveCutData n 2)

lemma nested_outer_edge_incidence (v:Fin 3≃Fin D.components)
    (houter:D.IsSide 0 {v 1,v 2})(hinner:D.IsSide 1 {v 2}):
    (D.edgeVertex (0,0)=v 0 ∧ D.edgeVertex (0,1)=v 1) ∨
      (D.edgeVertex (0,0)=v 1 ∧ D.edgeVertex (0,1)=v 0):=by
  have hc:=PlanarCut.side_crossing D 0 {v 1,v 2} houter
  have hs:=PlanarCut.side_mem_iff_of_ne D 1 0 {v 2} hinner (by decide)
  obtain ⟨i,hi⟩:=v.surjective (D.edgeVertex (0,0))
  obtain ⟨j,hj⟩:=v.surjective (D.edgeVertex (0,1))
  rw [←hi,←hj] at hc hs ⊢
  simp only [Finset.mem_insert,Finset.mem_singleton,v.injective.eq_iff] at hc hs ⊢
  clear hi hj
  fin_cases i <;> fin_cases j <;> simp_all [Xor]

lemma nested_inner_edge_incidence (v:Fin 3≃Fin D.components)
    (houter:D.IsSide 0 {v 1,v 2})(hinner:D.IsSide 1 {v 2}):
    (D.edgeVertex (1,0)=v 1 ∧ D.edgeVertex (1,1)=v 2) ∨
      (D.edgeVertex (1,0)=v 2 ∧ D.edgeVertex (1,1)=v 1):=by
  have hc:=PlanarCut.side_crossing D 1 {v 2} hinner
  have hs:=PlanarCut.side_mem_iff_of_ne D 0 1 {v 1,v 2} houter (by decide)
  obtain ⟨i,hi⟩:=v.surjective (D.edgeVertex (1,0))
  obtain ⟨j,hj⟩:=v.surjective (D.edgeVertex (1,1))
  rw [←hi,←hj] at hc hs ⊢
  simp only [Finset.mem_insert,Finset.mem_singleton,v.injective.eq_iff] at hc hs ⊢
  clear hi hj
  fin_cases i <;> fin_cases j <;> simp_all [Xor]

end WP.V5.Stage1.NestedPlanarRecognition
