import Papers.WP.Proof.Combinatorics.DenseTwoCarrierEndpoint.Source
import Papers.WP.Proof.Local.ActualCompleteKernelMean.Bound
import Papers.WP.Proof.Local.RootedOrbitLinear.Length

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
namespace WP.V5.DenseOverlap
open WP.External WP.Critical WP.V5.Local WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit
open WP.V5.SourceSlotRealization WP.V5.RootRegularity WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.CompleteMean
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{r n q:ℕ}

/-- No uniform asymptotic is assumed: this is genuine boundedness of one
fixed actual finite kernel on one physical box, including n=0. -/
theorem bounded_jointKernel_closed_box (S:CutSkeleton r q)(U:Finset (Fin q))(h d:Fin q→ℕ)(g n:ℕ)(W:ℝ):
 ∃C:ℝ,0≤C ∧∀x:Fin r→ℝ,(∀e,x e∈Icc (0:ℝ) W)→
 |(jointKernel P G S U h d g n x/cuspVolume G g n)/(n:ℝ)|≤C:=by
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
 have he(x:Fin r→ℝ)(hx:∀e,0≤x e):Q x=jointKernel P G S U h d g n x:=by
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
     (by
       intro i
       unfold MulticurveCutData.boundaryLengths
       cases (Fintype.equivFin ((S.cutData gen sigma).Boundary c)).symm i with
       | inl a=>exact le_rfl
       | inr e=>exact hx e.val.1)).symm
  · rfl
 have hcont:Continuous (fun x:Fin r→ℝ=>|(Q x/cuspVolume G g n)/(n:ℝ)|):=
  (hQ.div_const _ |>.div_const _).abs
 obtain ⟨C,hC⟩:=isCompact_Icc.bddAbove_image hcont.continuousOn
 refine ⟨max C 0,le_max_right _ _,?_⟩
 intro x hx
 have hx':x∈Icc (fun _:Fin r=>(0:ℝ)) (fun _=>W):=⟨fun e=>(hx e).1,fun e=>(hx e).2⟩
 have hh:=hC (Set.mem_image_of_mem (fun x:Fin r→ℝ=>|(Q x/cuspVolume G g n)/(n:ℝ)|) hx')
 rw [he x (fun e=>(hx e).1)] at hh
 exact hh.trans (le_max_left _ _)


/-- Genuine eventually O(n) bound on the complete one-root ACTUAL cut
kernel on its full closed physical box. The constant is constructed
from the proved dense uniform limit, not supplied as a source bound. -/
theorem eventually_one_root_kernel_linear (S:CutSkeleton r q)(hS:S.Connected)
 (c:Fin q)(hCover:∀e:Fin r,S.edgeVertex (e,0)=c∨S.edgeVertex (e,1)=c)
 (h d:Fin q→ℕ)(hRoot:WP.Stable (h c) (S.degree c+d c))
 (gs ns:ℕ→ℕ)(hg:Filter.Tendsto gs Filter.atTop Filter.atTop)
 (hd:Filter.Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) Filter.atTop Filter.atTop)
 (W:ℝ)(hW:0≤W):
 ∃C:ℝ,0<C ∧∀ᶠm in Filter.atTop,∀x:Fin r→ℝ,(∀e,x e∈Icc (0:ℝ) W)→
  jointKernel P G S {c} h d (gs m) (ns m) x/cuspVolume G (gs m) (ns m)≤C*(ns m:ℝ):=by
 have hRt:∀i∈({c}:Finset (Fin q)),WP.Stable (h i) (S.degree i+d i):=by
  intro i hi
  have he:i=c:=Finset.mem_singleton.mp hi
  subst i
  exact hRoot
 have hCov:∀e:Fin r,S.edgeVertex (e,0)∈({c}:Finset (Fin q))∨S.edgeVertex (e,1)∈({c}:Finset (Fin q)):=by
  intro e
  simpa only [Finset.mem_singleton] using hCover e
 have hu:=WP.V5.DenseTwoCarrier.actual_complete_dense_uniform P G S hS {c}
  (Or.inl (Finset.card_singleton _)) hCov h d hRt gs ns hg hd W hW
 simp only [Finset.card_singleton,pow_one] at hu
 obtain ⟨m0,hm0⟩:=Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one)
 obtain ⟨D,hD,hBound⟩:=bounded_jointKernel_closed_box (G:=G) S {c} h d (gs m0) (ns m0) W
 refine ⟨D+3,by linarith,?_⟩
 filter_upwards [Filter.eventually_ge_atTop m0,hd.eventually (Filter.eventually_gt_atTop (0:ℝ))] with m hm hnm
 intro x hx
 have hbox:x∈{x:Fin r→ℝ|∀e,x e∈Icc (0:ℝ) W}:=hx
 have hNear:|WP.V5.Local.SphereFamily.criticalModel P G S {c} h d x-
    (jointKernel P G S {c} h d (gs m) (ns m) x/cuspVolume G (gs m) (ns m))/(ns m:ℝ)|≤1:=by
  simpa only [Real.dist_eq] using (hm0 m hm x hbox).le
 have hNear0:|WP.V5.Local.SphereFamily.criticalModel P G S {c} h d x-
    (jointKernel P G S {c} h d (gs m0) (ns m0) x/cuspVolume G (gs m0) (ns m0))/(ns m0:ℝ)|≤1:=by
  simpa only [Real.dist_eq] using (hm0 m0 le_rfl x hbox).le
 have hCrit:=abs_sub_abs_le_abs_sub (WP.V5.Local.SphereFamily.criticalModel P G S {c} h d x)
  ((jointKernel P G S {c} h d (gs m0) (ns m0) x/cuspVolume G (gs m0) (ns m0))/(ns m0:ℝ))
 rw [abs_sub_comm] at hNear
 have hNow:=abs_sub_abs_le_abs_sub
  ((jointKernel P G S {c} h d (gs m) (ns m) x/cuspVolume G (gs m) (ns m))/(ns m:ℝ))
  (WP.V5.Local.SphereFamily.criticalModel P G S {c} h d x)
 have hAbs:|(jointKernel P G S {c} h d (gs m) (ns m) x/cuspVolume G (gs m) (ns m))/(ns m:ℝ)|≤D+3:=by
  linarith [hBound x hx]
 have hnp:0<(ns m:ℝ):=by
  by_contra hn
  have hz:ns m=0:=by exact_mod_cast (le_antisymm (le_of_not_gt hn) (Nat.cast_nonneg _))
  simp only [hz,Nat.cast_zero,zero_div,lt_self_iff_false] at hnm
 exact (div_le_iff₀ hnp).mp ((le_abs_self _).trans hAbs)

end WP.V5.DenseOverlap
