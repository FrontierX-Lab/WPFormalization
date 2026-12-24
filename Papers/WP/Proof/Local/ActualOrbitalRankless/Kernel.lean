import Papers.WP.Proof.Local.ActualOrbitalPhysical.Rank
import Papers.WP.Proof.Combinatorics.RootedOrbit.Assignments
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Window
import Papers.WP.Proof.Local.OriginalLeadingPattern.Discrete

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.OrbitalRankless
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.OrbitalSlotAverage
open WP.V5.SourceLabels WP.V5.RootCuspClass WP.V5.GlobalAllocation
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedOrbit
open WP.V5.RootRegularity WP.V5.OrbitalClass

/-- ALL individually labelled cusp maps and ALL exterior genera in the
original source fibre give the pre-existing complete jointKernel exactly. -/
theorem root_cusp_volume_sum {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {n k:ℕ}(p:SlotPattern k)(g h a:ℕ)(y:PositiveLengths (Fintype.card p.Edge)):
    (∑z:RootCuspAssignments p g h a (n:=n),
      ((skeleton p).cutData z.val.val.1 z.val.val.2).volumeProduct G y.val)=
    jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) g n y.val:=by
  let S:=skeleton p
  let U:Finset (Fin (Fintype.card (Vertex p))):={root p}
  let C:=completeAssignments S U (fun _=>h) (g:=g) (n:=n)
  let pred(z:C):Prop:=cutCuspHistogram z.val.2 (root p)=a
  let V(z:C):ℝ:=(S.cutData z.val.1 z.val.2).volumeProduct G y.val
  have hsub:(∑z:{z:C//pred z},V z.val)=∑z:C,if pred z then V z else 0:=by
    exact (Finset.sum_subtype (Finset.univ.filter pred)
      (by intro z;simp only [Finset.mem_filter,Finset.mem_univ,true_and]) V).symm.trans
      (Finset.sum_filter pred V)
  change (∑z:{z:C//pred z},V z.val)=_
  rw [hsub]
  calc
    _ = ∑z∈C,if cutCuspHistogram z.2 (root p)=a then
        (S.cutData z.1 z.2).volumeProduct G y.val else 0:=
      Finset.sum_coe_sort C (fun z=>if cutCuspHistogram z.2 (root p)=a then
        (S.cutData z.1 z.2).volumeProduct G y.val else 0)
    _ = ∑z∈assignments S U (fun _=>h) g n,
        assignmentWeight P G S U (fun _=>a) y.val z:=by
      dsimp only [C]
      rw [completeAssignments,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _hz
      have hc:(∀i∈U,cutCuspHistogram z.2 i=a)↔cutCuspHistogram z.2 (root p)=a:=by
        simp only [U,Finset.mem_singleton,forall_eq]
      by_cases hs:∀i,WP.Stable ((S.cutData z.1 z.2).genus i) ((S.cutData z.1 z.2).boundaryCount i)
      · rw [ite_eq_left hs]
        by_cases hh:cutCuspHistogram z.2 (root p)=a
        · rw [ite_eq_left hh,assignmentWeight,ite_eq_left ⟨hs,hc.mpr hh⟩]
        · have hn:¬((∀i,WP.Stable ((S.cutData z.1 z.2).genus i)
              ((S.cutData z.1 z.2).boundaryCount i)) ∧(∀i∈U,cutCuspHistogram z.2 i=a)):=
            fun he=>hh (hc.mp he.2)
          rw [ite_eq_right hh,assignmentWeight,ite_eq_right hn]
      · have hn:¬((∀i,WP.Stable ((S.cutData z.1 z.2).genus i)
            ((S.cutData z.1 z.2).boundaryCount i)) ∧(∀i∈U,cutCuspHistogram z.2 i=a)):=
          fun he=>hs he.1
        rw [ite_eq_right hs,assignmentWeight,ite_eq_right hn]
    _ = _ :=assignments_sum P G S U (fun _=>h) (fun _=>a) g n y.val

/-- Stable complete assignments themselves force the ORIGINAL root type
stable; no extra stable-source conclusion is assumed. -/
theorem root_cusp_assignment_stable {n k:ℕ}(p:SlotPattern k)(g h a:ℕ)
    (z:RootCuspAssignments p g h a (n:=n)):WP.Stable h (a+k):=by
  let D:=(skeleton p).cutData z.val.val.1 z.val.val.2
  have he:=(completeGenusFamily_exact (skeleton p) (skeleton_connected p) {root p}
    (fun _=>h) g z.val.val.1).mp
    (Finset.mem_product.mp (Finset.mem_filter.mp z.val.property).1).1
  have hgen:D.genus (root p)=h:=he.1 (root p) (Finset.mem_singleton_self _)
  have hcu:cuspCount D (root p)=a:=
    (WP.V5.Stage1.SkeletonSeries.cuspCount_histogram (skeleton p) z.val.val.1 z.val.val.2 (root p)).trans z.property
  have hbc:=carrier_boundaryCount D (root p) (labData p z.val.val.1 z.val.val.2)
  have hs:WP.Stable (D.genus (root p)) (D.boundaryCount (root p)):=
    (Finset.mem_filter.mp z.val.property).2 (root p)
  rw [hgen,hbc,hcu] at hs
  exact hs

variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Complete source slots identify the actual normalized root average
with the literal cusp-first vector. The full physical volume is retained;
zero-volume fibres require no division or extra premise. -/
theorem allocated_root_source_weight {n k:ℕ}(p:SlotPattern k)(g h a:ℕ)
    (z:RootCuspAssignments p g h a (n:=n))(st:WP.Stable h (a+k))
    (y:PositiveLengths (Fintype.card p.Edge))(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
    ((skeleton p).cutData z.val.val.1 z.val.val.2).volumeProduct G y.val*
      rootAverage M ((skeleton p).cutData z.val.val.1 z.val.val.2)
        (Finset.mem_filter.mp z.val.property).2 (root p) y f T=
    ((skeleton p).cutData z.val.val.1 z.val.val.2).volumeProduct G y.val*
      huangCarrierFibre G M h a k st (sourceRootLengths p y).val f T:=by
  let D:=(skeleton p).cutData z.val.val.1 z.val.val.2
  have hs:∀c,WP.Stable (D.genus c) (D.boundaryCount c):=(Finset.mem_filter.mp z.val.property).2
  have hk:1≤k:=WP.V5.OriginalLeadingPattern.pattern_order_pos p
  have hv:=root_volume_average_lab W0 Slices M N D hs (root p) k
    (labData p z.val.val.1 z.val.val.2) hk y f T B hf
  have hgen:D.genus (root p)=h:=by
    have he:=(completeGenusFamily_exact (skeleton p) (skeleton_connected p) {root p}
      (fun _=>h) g z.val.val.1).mp
      (Finset.mem_product.mp (Finset.mem_filter.mp z.val.property).1).1
    exact he.1 (root p) (Finset.mem_singleton_self _)
  have hcu:cuspCount D (root p)=a:=
    (WP.V5.Stage1.SkeletonSeries.cuspCount_histogram (skeleton p) z.val.val.1 z.val.val.2 (root p)).trans z.property
  have hvec:(fun i=>y.val (edgeOf D (root p) (labData p z.val.val.1 z.val.val.2) i))=
      (sourceRootLengths p y).val:=by
    funext i
    exact (source_slot_length p z.val.val.1 z.val.val.2 y.val i).symm
  exact hv.trans (congrArg (fun q=>D.volumeProduct G y.val*q)
    (fibre_type_congr M (D.genus (root p)) h (cuspCount D (root p)) a k hgen hcu
      _ st _ (sourceRootLengths p y).val hvec f T))

include W0 Slices N in
/-- The SAME actual root functional factors from the COMPLETE original
cusp/genus allocation sum, leaving ONE complete joint WP kernel. -/
theorem actual_root_cusp_kernel_sum {n k:ℕ}(p:SlotPattern k)(g h a:ℕ)
    (st:WP.Stable h (a+k))(y:PositiveLengths (Fintype.card p.Edge))
    (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
    (∑z:RootCuspAssignments p g h a (n:=n),
      ENNReal.ofReal (((skeleton p).cutData z.val.val.1 z.val.val.2).volumeProduct G y.val*
        rootAverage M ((skeleton p).cutData z.val.val.1 z.val.val.2)
          (Finset.mem_filter.mp z.val.property).2 (root p) y f T))=
    ENNReal.ofReal (huangCarrierFibre G M h a k st (sourceRootLengths p y).val f T)*
      ENNReal.ofReal (jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) g n y.val):=by
  have hs:=root_cusp_volume_sum (G:=G) (n:=n) p g h a y
  have hV(z:RootCuspAssignments p g h a (n:=n)):
      0≤((skeleton p).cutData z.val.val.1 z.val.val.2).volumeProduct G y.val:=
    Finset.prod_nonneg (fun _ _=>ENNReal.toReal_nonneg)
  calc
    _ = ∑z:RootCuspAssignments p g h a (n:=n),
        ENNReal.ofReal (((skeleton p).cutData z.val.val.1 z.val.val.2).volumeProduct G y.val)*
          ENNReal.ofReal (huangCarrierFibre G M h a k st (sourceRootLengths p y).val f T):=by
      apply Finset.sum_congr rfl
      intro z _hz
      rw [allocated_root_source_weight W0 Slices M N p g h a z st y f T B hf,
        ENNReal.ofReal_mul (hV z)]
    _ = ENNReal.ofReal (∑z:RootCuspAssignments p g h a (n:=n),
        ((skeleton p).cutData z.val.val.1 z.val.val.2).volumeProduct G y.val)*
        ENNReal.ofReal (huangCarrierFibre G M h a k st (sourceRootLengths p y).val f T):=by
      rw [ENNReal.ofReal_sum_of_nonneg (fun z _=>hV z),Finset.sum_mul]
    _ = _ :=by rw [hs,mul_comm]

end WP.V5.OrbitalRankless
