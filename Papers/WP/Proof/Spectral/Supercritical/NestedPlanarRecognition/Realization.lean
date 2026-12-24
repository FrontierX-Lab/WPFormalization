import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarRecognition.Incidence

/-! Construction of the complete actual path marking from the two nested
vertex sides, with physical edge order and every original cusp label fixed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.NestedPlanarRecognition
open WP.External WP.RandomGeometry WP.Critical Finset
open WP.V5.Stage1.NestedPlanarOrbits
open scoped Classical
variable {n:ℕ}(D:MulticurveCutData n 2)

/-- The path marking is genuinely constructed from actual cut incidence.
The vertex equality is an output of that construction, not a new field. -/
theorem exists_realization_of_nested_vertex_sides (v:Fin 3≃Fin D.components)
    (houter:D.IsSide 0 {v 1,v 2})(hinner:D.IsSide 1 {v 2})
    (hz:∀c,c≠v 0→D.genus c=0):
    ∃F:pathSkeleton.Realization D,F.vertices=v.symm ∧ (∀i∈planarVertices,F.genus i=0):=by
  have hend (e:Fin 2):
      (D.edgeVertex (e,0)=v e.castSucc ∧ D.edgeVertex (e,1)=v e.succ) ∨
      (D.edgeVertex (e,0)=v e.succ ∧ D.edgeVertex (e,1)=v e.castSucc):=by
    fin_cases e
    · exact nested_outer_edge_incidence D v houter hinner
    · exact nested_inner_edge_incidence D v houter hinner
  let flip:Fin 2→Bool:=fun e=>decide (D.edgeVertex (e,0)=v e.succ)
  let F:pathSkeleton.Realization D:={
    vertices:=v.symm
    flip:=flip
    edge_eq:=by
      intro e j
      have hn:v e.castSucc≠v e.succ:=v.injective.ne (by fin_cases e <;> decide)
      rcases hend e with h|h
      · have hf:flip e=false:=by simp [flip,h.1,hn]
        fin_cases j <;> simp [hf,h.1,h.2,pathSkeleton,Fin.ext_iff]
      · have hf:flip e=true:=by simp [flip,h.1]
        fin_cases j <;> simp [hf,h.1,h.2,pathSkeleton,Fin.ext_iff] }
  refine ⟨F,rfl,?_⟩
  intro i hi
  simp only [planarVertices,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact hz (v 1) (v.injective.ne (by decide))
  · exact hz (v 2) (v.injective.ne (by decide))

lemma cusp_count_at_vertex (v:Fin 3≃Fin D.components)(F:pathSkeleton.Realization D)
    (hv:F.vertices=v.symm)(i:Fin 3):
    cutCuspHistogram F.cusps i=(D.cuspSet {v i}).card:=by
  rw [cutCuspHistogram_eq_card,Fintype.card_subtype]
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,MulticurveCutData.cuspSet,
    Finset.mem_singleton,CutSkeleton.Realization.cusps,hv]
  exact Equiv.symm_apply_eq v

lemma outer_cusp_count (v:Fin 3≃Fin D.components)(F:pathSkeleton.Realization D)
    (hv:F.vertices=v.symm):
    (D.cuspSet {v 1,v 2}).card=cutCuspHistogram F.cusps 1+cutCuspHistogram F.cusps 2:=by
  have he:D.cuspSet {v 1,v 2}=D.cuspSet {v 1}∪D.cuspSet {v 2}:=by
    ext j
    simp [MulticurveCutData.cuspSet]
  have hd:Disjoint (D.cuspSet {v 1}) (D.cuspSet {v 2}):=by
    apply Finset.disjoint_left.mpr
    intro j hj1 hj2
    have h1:D.cuspVertex j=v 1:=by simpa [MulticurveCutData.cuspSet] using hj1
    have h2:D.cuspVertex j=v 2:=by simpa [MulticurveCutData.cuspSet] using hj2
    have hh:=v.injective (h1.symm.trans h2)
    exact (by decide:(1:Fin 3)≠2) hh
  rw [he,Finset.card_union_of_disjoint hd,←cusp_count_at_vertex D v F hv 1,←cusp_count_at_vertex D v F hv 2]

end WP.V5.Stage1.NestedPlanarRecognition
