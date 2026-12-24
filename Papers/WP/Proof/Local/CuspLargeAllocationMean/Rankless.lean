import Papers.WP.Proof.Local.CuspLargeAllocationMean.Allocation
import Papers.WP.Proof.Local.ActualOrbitalRankless.Interchange

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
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

/-- The original ambient NS WP NN integral, after genuinely exchanging
ALL allocation sums and cancelling the physical-edge r! at its unique
rank. The only factorial remaining is the original slot k!. -/
theorem original_nonsimple_wp_rankless_allocation_cusp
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
          ∑p:SlotPattern k.val,∑z:RootCuspAssignments p g h.val a.val (n:=n),
            ∫⁻y:PositiveLengths (Fintype.card p.Edge),
              ENNReal.ofReal (((skeleton p).cutData z.val.val.1 z.val.val.2).volumeProduct G y.val*
                rootAverage M ((skeleton p).cutData z.val.val.1 z.val.val.2)
                  (Finset.mem_filter.mp z.val.property).2 (root p) y f T)*
                  ∏i,ENNReal.ofReal (y.val i)
              ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T))
        else 0:=by
  let q:=⌊2*T/Real.pi⌋₊
  rw [show ⌊2*T/Real.pi⌋₊=q from rfl]
  let J(r:ℕ)(x:PositiveLengths r):ℝ≥0∞:=∏i,ENNReal.ofReal (x.val i)
  let V(r:ℕ)(k h a:Fin (q+3))(p:SlotPattern k.val)
      (z:RootCuspAssignments p g h.val a.val (n:=n))
      (e:Fin r≃Fin (Fintype.card p.Edge)):ℝ≥0∞:=
    ∫⁻x:PositiveLengths r,
      ENNReal.ofReal ((edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e).volumeProduct G x.val*
        rootAverage M (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
          (allocated_descriptor_stable p g h.val z.val e) (root p) x f T)*J r x
      ∂positiveLengthMeasure.restrict (physicalBox r (2*T))
  let U(r:ℕ)(k h a:Fin (q+3)):ℝ≥0∞:=
    if 2*h.val+a.val+k.val≤q+2 then ∑p:SlotPattern k.val,∑z,∑e,V r k h a p z e else 0
  have hstart:(∫⁻X,ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T)
      ∂G.wpMeasure g n (fun _=>0))=
      ∑r∈Finset.range (q+3),(r.factorial:ℝ≥0∞)⁻¹*
        ∑k:Fin (q+3),(k.val.factorial:ℝ≥0∞)⁻¹*∑h:Fin (q+3),∑a:Fin (q+3),U r k h a:=by
    rw [(original_nonsimple_wp_allocation_integral_cusp A hcA W0 Slices M N Top hg hn T hT hComplex hCusp f B hf hNonneg).2]
    apply Finset.sum_congr rfl
    intro r _hr
    congr 1
    exact actual_allocation_integral_interchange W0 Slices M N g q (2*T) f T B hf
  have reorder {O:Type}(s:Finset O)(c:O→ℝ≥0∞)(d:Fin (q+3)→ℝ≥0∞)
      (F:O→Fin (q+3)→Fin (q+3)→Fin (q+3)→ℝ≥0∞):
      (∑o∈s,c o*∑k:Fin (q+3),d k*∑h:Fin (q+3),∑a:Fin (q+3),F o k h a)=
      ∑k:Fin (q+3),d k*∑h:Fin (q+3),∑a:Fin (q+3),∑o∈s,c o*F o k h a:=by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _hk
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _hh
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _ha
    apply Finset.sum_congr rfl
    intro o _ho
    ac_rfl
  have hrange:(∑r∈Finset.range (q+3),(r.factorial:ℝ≥0∞)⁻¹*
        ∑k:Fin (q+3),(k.val.factorial:ℝ≥0∞)⁻¹*∑h:Fin (q+3),∑a:Fin (q+3),U r k h a)=
      ∑k:Fin (q+3),(k.val.factorial:ℝ≥0∞)⁻¹*∑h:Fin (q+3),∑a:Fin (q+3),
        ∑r∈Finset.range (q+3),(r.factorial:ℝ≥0∞)⁻¹*U r k h a:=by
    exact reorder (Finset.range (q+3)) (fun r:ℕ=>(r.factorial:ℝ≥0∞)⁻¹)
      (fun k=>(k.val.factorial:ℝ≥0∞)⁻¹) U
  refine hstart.trans (hrange.trans ?_)
  apply Finset.sum_congr rfl
  intro k _hk
  congr 1
  apply Finset.sum_congr rfl
  intro h _hh
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases hb:2*h.val+a.val+k.val≤q+2
  · simp only [U,ite_eq_left hb]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _hp
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _hz
    simpa only [V,J,Finset.mul_sum] using actual_pattern_edge_rank_sum W0 Slices M N p z.val.val.1 z.val.val.2
      (Finset.mem_filter.mp z.val.property).2 q k.isLt (2*T) f T B hf
  · simp [U,hb]

end WP.V5.CuspAllocation
