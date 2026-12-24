import Papers.WP.Proof.RandomGeometry.PlanarCutTreeBudget
import Papers.WP.Proof.RandomGeometry.PantsCutClassification

/-! Euler cost and vertex/path length on the SAME labelled planar side of
an actual stable cut. This is combinatorial incidence, not a metric model
identification or a Neumann estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.LogCuspBudget
open WP.External WP.RandomGeometry Finset
variable {n r:ℕ}(D:MulticurveCutData n r)

/-- Stability charges at least one Euler unit for each actual vertex. -/
lemma planar_side_vertex_budget
    (hs:∀c,2<2*D.genus c+D.boundaryCount c)
    (e:Fin r)(U:Finset (Fin D.components))(hU:D.IsSide e U)(hg:D.SideGenus U 0):
    U.card+1≤(D.cuspSet U).card:=by
  have hbound:3*U.card≤2*(∑c∈U,D.genus c)+∑c∈U,D.boundaryCount c:=by
    calc
      _=∑_c∈U,3:=by simp [mul_comm]
      _≤∑c∈U,(2*D.genus c+D.boundaryCount c):=Finset.sum_le_sum (fun c _=>hs c)
      _=_:=by rw [Finset.sum_add_distrib,Finset.mul_sum]
  have hinc:=cut_boundary_incidence_sum D U
  have hcross:(D.crossingEdges U).card=1:=by rw [hU.2.2.1];simp
  change (∑c∈U,D.genus c)+(D.internalEdges U).card+1=U.card+0 at hg
  omega

/-- The complete side Euler cost, with every original cusp and crossing slot. -/
lemma planar_side_euler_cost (e:Fin r)(U:Finset (Fin D.components))
    (hU:D.IsSide e U)(hg:D.SideGenus U 0):
    (∑c∈U,(((2*D.genus c+D.boundaryCount c:ℕ):ℝ)-2))=((D.cuspSet U).card:ℝ)-1:=by
  have hinc:=cut_boundary_incidence_sum D U
  have hcross:(D.crossingEdges U).card=1:=by rw [hU.2.2.1];simp
  change (∑c∈U,D.genus c)+(D.internalEdges U).card+1=U.card+0 at hg
  have hincR:((∑c∈U,D.boundaryCount c:ℕ):ℝ)=
      ((D.cuspSet U).card:ℝ)+2*((D.internalEdges U).card:ℝ)+1:=by exact_mod_cast (hcross ▸ hinc)
  have hgR:((∑c∈U,D.genus c:ℕ):ℝ)+((D.internalEdges U).card:ℝ)+1=(U.card:ℝ):=by exact_mod_cast hg
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  norm_num at *
  linarith

/-- A no-repeat path contained in this actual side cannot exceed its cusp
budget. The statement also covers the empty path. -/
lemma planar_side_path_budget
    (hs:∀c,2<2*D.genus c+D.boundaryCount c)
    (e:Fin r)(U:Finset (Fin D.components))(hU:D.IsSide e U)(hg:D.SideGenus U 0)
    (p:List (Fin D.components))(hp:p.Nodup)(hmem:∀c∈p,c∈U):
    p.length+1≤(D.cuspSet U).card:=by
  have hsub:p.toFinset⊆U:=by
    intro c hc
    exact hmem c (List.mem_toFinset.mp hc)
  have hc:=Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hp] at hc
  exact (Nat.add_le_add_right hc 1).trans (planar_side_vertex_budget D hs e U hU hg)

/-- With the whole-cut tree proof, all these vertices really have genus zero. -/
lemma whole_tree_planar_branch_budget (hc:D.ConnectedWithin univ)
    (hcuts:∀e,∃U,D.IsSide e U)(hs:∀c,2<2*D.genus c+D.boundaryCount c)
    (e:Fin r)(U:Finset (Fin D.components))(hU:D.IsSide e U)(hg:D.SideGenus U 0):
    (∀c∈U,D.genus c=0) ∧U.card+1≤(D.cuspSet U).card ∧
      (∑c∈U,((D.boundaryCount c:ℝ)-2))=((D.cuspSet U).card:ℝ)-1:=by
  have hz:=PlanarCut.planar_side_genus_zero D hc hcuts e U hU hg
  refine ⟨hz,planar_side_vertex_budget D hs e U hU hg,?_⟩
  have he:=planar_side_euler_cost D e U hU hg
  convert he using 1
  apply Finset.sum_congr rfl
  intro c hc
  simp [hz c hc]

end WP.V5.Stage1.LogCuspBudget
