import Papers.WP.Proof.Spectral.Supercritical.RootLeafIsolation.Connectivity
import Papers.WP.Proof.Spectral.Supercritical.LogCuspBudget.BranchEuler

/-! Stability gives a strictly positive integer Euler charge at every actual
vertex. Thus strict nesting of planar vertex sides entails strict nesting of
their original labelled cusp sets, including intermediate branching pieces. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.RootLeafIsolation
open WP.External WP.RandomGeometry WP.Critical Finset
open WP.V5.Stage1.NestedPlanarRecognition
open scoped Classical
variable {n r:ℕ}(D:MulticurveCutData n r)

lemma strict_cusp_subset_of_planar_side_subset
    (hs:∀c,Stable (D.genus c) (D.boundaryCount c))
    (e f:Fin r)(U V:Finset (Fin D.components))
    (hU:D.IsSide e U)(hgU:D.SideGenus U 0)
    (hV:D.IsSide f V)(hgV:D.SideGenus V 0)(hUV:U⊂V):
    D.cuspSet U⊂D.cuspSet V:=by
  let cost:Fin D.components→ℝ:=fun c=>((2*D.genus c+D.boundaryCount c:ℕ):ℝ)-2
  have hpos (c:Fin D.components):0<cost c:=by
    have hcs:2<2*D.genus c+D.boundaryCount c:=hs c
    have hcr:(2:ℝ)<((2*D.genus c+D.boundaryCount c:ℕ):ℝ):=by exact_mod_cast hcs
    dsimp [cost]
    linarith
  have hsub:U⊆V:=(Finset.ssubset_iff_subset_ne.mp hUV).1
  have hdiff:(V\U).Nonempty:=Finset.sdiff_nonempty_of_card_lt_card (Finset.card_lt_card hUV)
  have hp:0<∑c∈V\U,cost c:=Finset.sum_pos (fun c _=>hpos c) hdiff
  have hadd:(∑c∈V\U,cost c)+(∑c∈U,cost c)=∑c∈V,cost c:=Finset.sum_sdiff hsub
  have hEu:=LogCuspBudget.planar_side_euler_cost D e U hU hgU
  have hEv:=LogCuspBudget.planar_side_euler_cost D f V hV hgV
  change (∑c∈U,cost c)=((D.cuspSet U).card:ℝ)-1 at hEu
  change (∑c∈V,cost c)=((D.cuspSet V).card:ℝ)-1 at hEv
  have hcardR:((D.cuspSet U).card:ℝ)<((D.cuspSet V).card:ℝ):=by linarith
  have hcard:(D.cuspSet U).card<(D.cuspSet V).card:=by exact_mod_cast hcardR
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro j hj
    exact Finset.mem_filter.mpr ⟨mem_univ _,hsub (Finset.mem_filter.mp hj).2⟩
  · intro he
    exact (Nat.ne_of_lt hcard) (congrArg Finset.card he)

end WP.V5.Stage1.RootLeafIsolation
