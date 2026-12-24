import Papers.WP.Proof.Local.ActualOrbitalClassAssignment.Isomorphism
import Papers.WP.Proof.Local.SourceRootCuspClasses.Actual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.OrbitalClass
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

open WP.V5.RootFibre WP.V5.OrbitalChildProduct

open WP.V5.OrbitalVolume WP.V5.CutOrbital
open WP.V5.OrbitalSlotAverage WP.V5.CutLabCovariance
open WP.V5.RootCuspClass WP.V5.CutEdgeReindex WP.V5.GlobalAllocation
open WP.V5.SourceSlotRealization WP.V5.SourceLabels WP.Critical
/-- The actual AH root weight, through ALL original numeric classes and
EVERY original cusp/genus allocation. Full descriptor isomorphisms are
summed before the genuine orientation index cancels. No tuple value is
reinterpreted as AH. -/
theorem actual_typed_orbital_class_sum
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    (Top:MulticurveTopology.{u,v,w,z} G H) {n r k:ℕ}
    (p:SlotPattern k) (g h0 a:ℕ) (hk:1≤k)
    (x:PositiveLengths r) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) :
    let _ : ∀o:Top.Orbit g n r,Fintype (TypedMatching (Top.cut o) p h0 a):=
      fun o=>typedMatchingFintype (Top.cut o) p g h0 a (Top.cut_euler o) (Top.cut_stable o)
    (∑o:Top.Orbit g n r,(Top.coefficient o).toReal*
      ∑A:TypedMatching (Top.cut o) p h0 a,
        (Top.cut o).volumeProduct G x.val*
          rootAverage M (Top.cut o) (Top.cut_stable o) A.1 x f T)=
    ∑z:RootCuspAssignments p g h0 a (n:=n),∑e:Fin r≃Fin (Fintype.card p.Edge),
      (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e).volumeProduct G x.val*
        rootAverage M (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
          (allocated_descriptor_stable p g h0 z.val e) (root p) x f T :=by
  dsimp only
  let inst(o:Top.Orbit g n r):Fintype (TypedMatching (Top.cut o) p h0 a):=
    typedMatchingFintype (Top.cut o) p g h0 a (Top.cut_euler o) (Top.cut_stable o)
  let insF(o:Top.Orbit g n r):Fintype (FilteredGlobalMatching (Top.cut o) p g h0 a):=
    filteredGlobalMatchingFintype (Top.cut o) p g h0 a
  let weight(z:RootCuspAssignments p g h0 a (n:=n))(e:Fin r≃Fin (Fintype.card p.Edge)):ℝ:=
    (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e).volumeProduct G x.val*
      rootAverage M (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
        (allocated_descriptor_stable p g h0 z.val e) (root p) x f T
  calc
    _ = ∑o:Top.Orbit g n r,(Top.coefficient o).toReal*
        ∑A:FilteredGlobalMatching (Top.cut o) p g h0 a,
          weight ⟨A.val.1,A.property⟩ A.val.2.1:=by
      apply Finset.sum_congr rfl
      intro o _ho
      congr 1
      refine (typed_root_weight_sum (Top.cut o) p g h0 a (Top.cut_euler o) (Top.cut_stable o)
        (fun c=>(Top.cut o).volumeProduct G x.val*
          rootAverage M (Top.cut o) (Top.cut_stable o) c x f T)).trans ?_
      apply Finset.sum_congr rfl
      intro A _hA
      let z:RootCuspAssignments p g h0 a (n:=n):=⟨A.val.1,A.property⟩
      let e:=A.val.2.1
      let Q:=edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e
      let I:(Top.cut o).Isomorphism Q:=A.val.2.2
      let side:CarrierSide Q (root p)≃
          CarrierSide ((skeleton p).cutData z.val.val.1 z.val.val.2) (root p):=
        (halfSideEquiv e).subtypeEquiv (by intro q;rfl)
      let L:Fin k≃CarrierSide Q (root p):=
        (labData p z.val.val.1 z.val.val.2).trans side.symm
      have hi:=isomorphism_root_weight W0 Slices M N I.symm
        (allocated_descriptor_stable p g h0 z.val e) (root p) k L hk x f T B hf
      exact hi.symm
    _ = _ :=filtered_class_assignment_sum p g h0 a Top weight

end WP.V5.OrbitalClass
