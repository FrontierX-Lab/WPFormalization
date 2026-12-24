import Papers.WP.Proof.Combinatorics.LeadingCut.Tree

/-! Original labelled two-edge sphere cuts. No selected weak planar-side
tag is used: Euler and connectivity force the actual three-vertex tree. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace WP.V5.SphereSimple
open WP.External WP.RandomGeometry.PlanarCut WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.LeadingCut
variable {n : ℕ} (D : MulticurveCutData n 2)

theorem sphere_two_edge_genera (hc : D.ConnectedWithin Finset.univ)
    (he : (∑ c, D.genus c)+2+1=0+D.components) :
    D.components=3 ∧ ∀ c, D.genus c=0 := by
  have hQ := connected_components_le D hc
  have hs : (∑ c, D.genus c)=0 := by omega
  refine ⟨by omega,fun c => ?_⟩
  have h := Finset.single_le_sum (fun i _ => Nat.zero_le (D.genus i))
    (Finset.mem_univ c)
  omega

theorem sphere_two_edge_tree (hc : D.ConnectedWithin Finset.univ)
    (he : (∑ c, D.genus c)+2+1=0+D.components) :
    (graph D).IsTree :=
  tree_of_original_count D hc (sphere_two_edge_genera D hc he).1

theorem sphere_two_edge_endpoints_ne (hc : D.ConnectedWithin Finset.univ)
    (he : (∑ c, D.genus c)+2+1=0+D.components) (e : Fin 2) :
    D.edgeVertex (e,0) ≠ D.edgeVertex (e,1) := by
  have hv := (originalEdgeEquiv D hc (sphere_two_edge_genera D hc he).1 e).property
  rw [originalEdgeEquiv_val] at hv
  exact ((graph D).mem_edgeSet.mp hv).1

def edgeEndpoints (e : Fin 2) : Finset (Fin D.components) := by
  classical
  exact {D.edgeVertex (e,0),D.edgeVertex (e,1)}

theorem sphere_two_edge_endpoint_sets_ne (hc : D.ConnectedWithin Finset.univ)
    (he : (∑ c, D.genus c)+2+1=0+D.components) :
    edgeEndpoints D 0 ≠ edgeEndpoints D 1 := by
  classical
  intro h
  have ha : D.edgeVertex (0,0) = D.edgeVertex (1,0) ∨
      D.edgeVertex (0,0) = D.edgeVertex (1,1) := by
    have hm : D.edgeVertex (0,0) ∈ edgeEndpoints D 1 := by rw [←h]; simp [edgeEndpoints]
    simpa [edgeEndpoints] using hm
  have hb : D.edgeVertex (0,1) = D.edgeVertex (1,0) ∨
      D.edgeVertex (0,1) = D.edgeVertex (1,1) := by
    have hm : D.edgeVertex (0,1) ∈ edgeEndpoints D 1 := by rw [←h]; simp [edgeEndpoints]
    simpa [edgeEndpoints] using hm
  have hp : edgePair D 0 = edgePair D 1 := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact False.elim (sphere_two_edge_endpoints_ne D hc he 0 (ha.trans hb.symm))
    · exact Sym2.eq_iff.mpr (Or.inl ⟨ha,hb⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨ha,hb⟩)
    · exact False.elim (sphere_two_edge_endpoints_ne D hc he 0 (ha.trans hb.symm))
  exact (by decide : (0 : Fin 2) ≠ 1)
    (original_edgePair_injective D hc (sphere_two_edge_genera D hc he).1 hp)

theorem sphere_two_edge_unique_middle (hc : D.ConnectedWithin Finset.univ)
    (he : (∑ c, D.genus c)+2+1=0+D.components) :
    ∃! c, c ∈ edgeEndpoints D 0 ∧ c ∈ edgeEndpoints D 1 := by
  classical
  let A := edgeEndpoints D 0
  let B := edgeEndpoints D 1
  have hA : A.card = 2 := by
    exact Finset.card_pair (sphere_two_edge_endpoints_ne D hc he 0)
  have hB : B.card = 2 := by
    exact Finset.card_pair (sphere_two_edge_endpoints_ne D hc he 1)
  have hU : (A ∪ B).card ≤ 3 := by
    have h := Finset.card_le_card (Finset.subset_univ (A ∪ B))
    simpa only [Finset.card_univ,Fintype.card_fin,(sphere_two_edge_genera D hc he).1] using h
  have hsum := Finset.card_union_add_card_inter A B
  have hI : 1 ≤ (A ∩ B).card := by omega
  have hI' : (A ∩ B).card ≤ 1 := by
    by_contra h
    have hi2 : 2 ≤ (A ∩ B).card := by omega
    have ha : A ∩ B = A := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_left (by omega)
    have hb : A ∩ B = B := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_right (by omega)
    exact sphere_two_edge_endpoint_sets_ne D hc he (ha.symm.trans hb)
  obtain ⟨c,hc'⟩ := Finset.card_eq_one.mp (by omega : (A ∩ B).card=1)
  refine ⟨c,?_,?_⟩
  · have hm : c ∈ A ∩ B := by rw [hc']; simp
    exact Finset.mem_inter.mp hm
  · intro d hd
    have hm : d ∈ A ∩ B := Finset.mem_inter.mpr hd
    simpa only [hc',Finset.mem_singleton] using hm

end WP.V5.SphereSimple
