import Papers.WP.Proof.Local.ActualCompleteKernelMean.Numeric

/-! True local boundedness of the actual complete kernel, including zero
length boundary faces, via its already proved finite WP polynomial. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.CompleteMean
open WP.External WP.Critical WP.V5.Local WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit
open WP.V5.SourceSlotRealization WP.V5.RootRegularity WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.CutEdgeReindex
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{r n q:ℕ}

lemma continuous_cut_boundaryLengths (D:MulticurveCutData n r)(c:Fin D.components):
 Continuous (fun x:Fin r→ℝ=>D.boundaryLengths x c):=by
 apply continuous_pi
 intro i
 unfold MulticurveCutData.boundaryLengths
 cases (Fintype.equivFin (D.Boundary c)).symm i with
 | inl a=>exact continuous_const
 | inr e=>exact continuous_apply e.val.1

/-- No uniform asymptotic is assumed: this is genuine boundedness of one
fixed actual finite kernel on one physical box, including n=0. -/
theorem bounded_jointKernel_on_box (S:CutSkeleton r q)(U:Finset (Fin q))(h d:Fin q→ℕ)(g n:ℕ)(W:ℝ):
 ∃C:ℝ,0≤C ∧∀y:PositiveLengths r,y∈physicalBox r W→
 |(jointKernel P G S U h d g n y.val/cuspVolume G g n)/(n:ℝ)|≤C:=by
 let Q:(Fin r→ℝ)→ℝ:=fun x=>
  ∑gen∈completeGenusFamily r U h g,∑sigma:Fin n→Fin q,
   if ((∀c,WP.Stable ((S.cutData gen sigma).genus c) ((S.cutData gen sigma).boundaryCount c)) ∧
     (∀i∈U,cutCuspHistogram sigma i=d i))
   then ∏c:Fin (S.cutData gen sigma).components,
    WP.boundaryVolumeModel P ((S.cutData gen sigma).genus c)
      ((S.cutData gen sigma).boundaryCount c) ((S.cutData gen sigma).boundaryLengths x c)
   else 0
 have hQ:Continuous Q:=by
  dsimp only [Q]
  apply continuous_finsetSum
  intro gen _hgen
  apply continuous_finsetSum
  intro sigma _hsigma
  split_ifs
  · apply continuous_finsetProd
    intro c _hc
    have hp:Continuous (fun L:Fin ((S.cutData gen sigma).boundaryCount c)→ℝ=>
     WP.boundaryVolumeModel P ((S.cutData gen sigma).genus c) ((S.cutData gen sigma).boundaryCount c) L):=by
      unfold WP.boundaryVolumeModel
      fun_prop
    exact hp.comp (continuous_cut_boundaryLengths (S.cutData gen sigma) c)
  · exact continuous_const
 have he(y:PositiveLengths r):Q y.val=jointKernel P G S U h d g n y.val:=by
  dsimp only [Q]
  unfold jointKernel rootCuspKernel
  apply Finset.sum_congr rfl
  intro gen _hgen
  apply Finset.sum_congr rfl
  intro sigma _hsigma
  split_ifs with hh
  · unfold MulticurveCutData.volumeProduct
    apply Finset.prod_congr rfl
    intro c _hc
    exact (WP.Geometry.wpVolume_eq_boundaryVolumeModel P G ((S.cutData gen sigma).genus c)
     ((S.cutData gen sigma).boundaryCount c) _ (hh.1 c)
     (positive_cut_boundaryLengths (S.cutData gen sigma) y c)).symm
  · rfl
 have hcont:Continuous (fun x:Fin r→ℝ=>|(Q x/cuspVolume G g n)/(n:ℝ)|):=
  (hQ.div_const _ |>.div_const _).abs
 obtain ⟨C,hC⟩:=isCompact_Icc.bddAbove_image hcont.continuousOn
 refine ⟨max C 0,le_max_right _ _,?_⟩
 intro y hy
 have hy':y.val∈Icc (fun _:Fin r=>(0:ℝ)) (fun _=>W):=⟨fun e=>(y.property e).le,hy⟩
 have hh:=hC (Set.mem_image_of_mem (fun x:Fin r→ℝ=>|(Q x/cuspVolume G g n)/(n:ℝ)|) hy')
 rw [he y] at hh
 exact hh.trans (le_max_left _ _)

end WP.V5.CompleteMean
