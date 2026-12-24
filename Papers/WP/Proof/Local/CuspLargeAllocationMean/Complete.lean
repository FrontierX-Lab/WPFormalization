import Papers.WP.Proof.Local.CuspLargeAllocationMean.Rankless
import Papers.WP.Proof.Local.ActualOrbitalRankless.Source
import Papers.WP.Proof.Local.ActualOrbitalRankless.Kernel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.CuspAllocation
open WP.V5.OrbitalRankless
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.CutEdgeReindex WP.V5.Stage1.PairEdges WP.V5.OrbitalExpanded
open WP.V5.SourceLabels WP.V5.RootCuspClass WP.V5.GlobalAllocation
open WP.V5.OrbitalAllocation WP.V5.OrbitalPhysical WP.V5.OrbitalPartition
open WP.V5.Stage1.RootedGenus WP.V5.RootRegularity

/-- The ORIGINAL nonsimple WP orbital NN integral is the actual finite
kernel formula: full genus/cusp allocation, actual root filling average,
ONE joint WP kernel and ONE physical Jacobian. No mean or L1 hypothesis
is supplied, and no tuple observable occurs. -/
theorem original_nonsimple_wp_complete_kernel_cusp
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n:ℕ} (hg:WP.Stable g n) (hn:3≤n)
    (T:ℝ) (hT:0≤T) (hComplex:2*T/Real.pi+2<2*(g:ℝ)+(n:ℝ)) (hCusp:⌊2*T/Real.pi⌋₊+2<n)
    (f:ℝ→ℝ) (B:ℝ) (hf:HuangTest f T B) (hNonneg:∀x,0≤f x) :
    (∫⁻X,ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T)
      ∂G.wpMeasure g n (fun _=>0))=
    ∑k:Fin (⌊2*T/Real.pi⌋₊+3),(k.val.factorial:ℝ≥0∞)⁻¹*
      ∑h:Fin (⌊2*T/Real.pi⌋₊+3),∑a:Fin (⌊2*T/Real.pi⌋₊+3),
        if 2*h.val+a.val+k.val≤⌊2*T/Real.pi⌋₊+2 then
          ∑p:SlotPattern k.val,if st:WP.Stable h.val (a.val+k.val) then
            ∫⁻y:PositiveLengths (Fintype.card p.Edge),
              ENNReal.ofReal (huangCarrierFibre G M h.val a.val k.val st
                (sourceRootLengths p y).val f T)*
              ENNReal.ofReal (jointKernel P G (skeleton p) {root p}
                (fun _=>h.val) (fun _=>a.val) g n y.val)*
              ∏i,ENNReal.ofReal (y.val i)
              ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T))
          else 0
        else 0:=by
  rw [original_nonsimple_wp_rankless_allocation_cusp A hcA W0 Slices M N Top hg hn T hT hComplex hCusp f B hf hNonneg]
  apply Finset.sum_congr rfl
  intro k _hk
  congr 1
  apply Finset.sum_congr rfl
  intro h _hh
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases hb:2*h.val+a.val+k.val≤⌊2*T/Real.pi⌋₊+2
  · simp only [ite_eq_left hb]
    apply Finset.sum_congr rfl
    intro p _hp
    by_cases st:WP.Stable h.val (a.val+k.val)
    · simp only [dite_eq_left st]
      let mu:Measure (PositiveLengths (Fintype.card p.Edge)):=
        positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T))
      let V(z:RootCuspAssignments p g h.val a.val (n:=n))
          (y:PositiveLengths (Fintype.card p.Edge)):ℝ≥0∞:=
        ENNReal.ofReal (((skeleton p).cutData z.val.val.1 z.val.val.2).volumeProduct G y.val*
          rootAverage M ((skeleton p).cutData z.val.val.1 z.val.val.2)
            (Finset.mem_filter.mp z.val.property).2 (root p) y f T)
      let J(y:PositiveLengths (Fintype.card p.Edge)):ℝ≥0∞:=∏i,ENNReal.ofReal (y.val i)
      have hm(z:RootCuspAssignments p g h.val a.val (n:=n)):Measurable (fun y=>V z y*J y):=
        (measurable_root_weight W0 Slices M N _ (Finset.mem_filter.mp z.val.property).2
          (root p) f T B hf).ennreal_ofReal.mul (Finset.measurable_prod _
            (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal))
      calc
        _ = ∫⁻y,∑z:RootCuspAssignments p g h.val a.val (n:=n),V z y*J y ∂mu:=
          (lintegral_finsetSum _ (fun z _=>hm z)).symm
        _ = _ :=by
          apply lintegral_congr_ae
          refine Filter.Eventually.of_forall (fun y=>?_) 
          dsimp only
          rw [←Finset.sum_mul,actual_root_cusp_kernel_sum W0 Slices M N p g h.val a.val st y f T B hf]
    · simp only [dite_eq_right st]
      let _:IsEmpty (RootCuspAssignments p g h.val a.val (n:=n)):=
        ⟨fun z=>st (root_cusp_assignment_stable p g h.val a.val z)⟩
      exact Finset.sum_eq_zero (fun z _=>isEmptyElim z)
  · simp only [ite_eq_right hb]

end WP.V5.CuspAllocation
