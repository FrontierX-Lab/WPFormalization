import Papers.WP.Proof.RandomGeometry.PrimitiveOneEdgeClassification
import Papers.WP.Proof.RandomGeometry.CutBoundaryProduct

/-! The actual complete one-edge cut of a sphere has precisely two
stable genus-zero caps; all original cusp and edge-side labels are kept. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace WP.V5.Stage1.SphereEdge
open Set WP.External WP.RandomGeometry
variable {n:ℕ}(D:MulticurveCutData n 1)

/-- The original Euler equation and genuine graph connectivity force two
components and genus zero at EVERY component, without selecting a root. -/
theorem sphere_one_edge_genera
    (hc:D.ConnectedWithin Finset.univ)
    (he:(∑c,D.genus c)+1+1=0+D.components):
    D.components=2 ∧ ∀c,D.genus c=0:=by
  have hQ:=OneEdgeCut.components_le_two D hc
  have hs:(∑c,D.genus c)=0:=by omega
  refine ⟨by omega,?_⟩
  intro c
  have hm:=Finset.single_le_sum (fun i _=>Nat.zero_le (D.genus i)) (Finset.mem_univ c)
  omega

/-- A true connected two-vertex one-edge cut has exactly ONE physical
side at each component. Two sides cannot be collapsed into one slot. -/
theorem one_edge_side_card
    (hc:D.ConnectedWithin Finset.univ)(hQ:D.components=2)(c:Fin D.components):
    Fintype.card {e:Fin 1×Fin 2//D.edgeVertex e=c}=1:=by
  let _ : Subsingleton {e:Fin 1×Fin 2//D.edgeVertex e=c}:=⟨by
    intro a b
    exact Subtype.ext (OneEdgeCut.edgeVertex_injective D hc hQ (a.property.trans b.property.symm))⟩
  obtain ⟨e,he⟩:=WP.Critical.CutGraphData.edgeVertex_surjective D (by norm_num) hc c
  let _ : Unique {e:Fin 1×Fin 2//D.edgeVertex e=c}:=
    ⟨⟨e,he⟩,fun a=>Subsingleton.elim _ _⟩
  exact Fintype.card_unique

/-- Full physical boundary catalogue: every cap has its original cusps
plus exactly ONE original cut-side slot. -/
theorem one_edge_boundaryCount
    (hc:D.ConnectedWithin Finset.univ)(hQ:D.components=2)(c:Fin D.components):
    D.boundaryCount c=Fintype.card {i:Fin n//D.cuspVertex i=c}+1:=by
  unfold MulticurveCutData.boundaryCount MulticurveCutData.Boundary
  rw [Fintype.card_sum,one_edge_side_card D hc hQ c]

/-- Stability forces at least two actual original cusps in each cap. -/
theorem sphere_one_edge_cap_cusps
    (hc:D.ConnectedWithin Finset.univ)
    (he:(∑c,D.genus c)+1+1=0+D.components)
    (hs:∀c,WP.Stable (D.genus c) (D.boundaryCount c)):
    ∀c,2≤Fintype.card {i:Fin n//D.cuspVertex i=c}:=by
  obtain ⟨hQ,hg⟩:=sphere_one_edge_genera D hc he
  intro c
  have h:=hs c
  rw [hg c,one_edge_boundaryCount D hc hQ c] at h
  change 2<2*0+(Fintype.card {i:Fin n//D.cuspVertex i=c}+1) at h
  omega

/-- Every component is detected by an actual cusp label; this is derived
from stability, rather than postulated as a marking property. -/
theorem sphere_cuspVertex_surjective
    (hc:D.ConnectedWithin Finset.univ)
    (he:(∑c,D.genus c)+1+1=0+D.components)
    (hs:∀c,WP.Stable (D.genus c) (D.boundaryCount c)):
    Function.Surjective D.cuspVertex:=by
  intro c
  have hpos:0<Fintype.card {i:Fin n//D.cuspVertex i=c}:=
    lt_of_lt_of_le (by norm_num:0<2) (sphere_one_edge_cap_cusps D hc he hs c)
  obtain ⟨i⟩:=Fintype.card_pos_iff.mp hpos
  exact ⟨i.val,i.property⟩

end WP.V5.Stage1.SphereEdge
