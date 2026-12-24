import Papers.WP.Proof.Local.ActualOrbitalClassAssignment.Assignments
import Papers.WP.Proof.Local.SourceRootTypes.Values
import Papers.WP.Proof.Local.SourceRootCuspClasses.Flat

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.OrbitalBoundedClass
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

open WP.V5.RootFibre WP.V5.OrbitalChildProduct

open WP.V5.OrbitalVolume WP.V5.CutOrbital
open WP.V5.OrbitalSlotAverage WP.V5.CutLabCovariance
open WP.V5.RootCuspClass WP.V5.CutEdgeReindex WP.V5.GlobalAllocation
open WP.V5.SourceSlotRealization WP.V5.SourceLabels WP.Critical
open WP.V5.OrbitalClass WP.V5.RootType WP.V5.SlotMatching
/-- Pure finite source-index order; no integral or limiting result is
introduced as a field. The actual AH kernel is supplied in the consumer. -/
theorem reorder_source_index_sum {O:Type*}[Fintype O](q:ℕ)
    (coeff:O→ℝ)(factor:Fin (q+3)→ℝ)
    (F:O→Fin (q+3)→Fin (q+3)→Fin (q+3)→ℝ) :
    (∑o:O,coeff o*∑k:Fin (q+3),factor k*∑h:Fin (q+3),∑a:Fin (q+3),F o k h a)=
      ∑k:Fin (q+3),factor k*∑h:Fin (q+3),∑a:Fin (q+3),∑o:O,coeff o*F o k h a :=by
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
  ring

/-- The FULL original bounded k/h/a source expansion, regrouped from ALL
numeric cut classes to ALL original cusp/genus/physical-edge assignments
with their actual AH weights. No tuple observable or extra genus window. -/
theorem actual_bounded_orbital_class_sum
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    (Top:MulticurveTopology.{u,v,w,z} G H) {n r:ℕ} (g q:ℕ)
    (x:PositiveLengths r) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) :
    (∑o:Top.Orbit g n r,(Top.coefficient o).toReal*
      rootTypeExpandedValue (Top.cut o) g (Top.cut_euler o) (Top.cut_stable o) q
        (fun c=>(Top.cut o).volumeProduct G x.val*
          rootAverage M (Top.cut o) (Top.cut_stable o) c x f T))=
    ∑k:Fin (q+3),(k.val.factorial:ℝ)⁻¹*∑h:Fin (q+3),∑a:Fin (q+3),
      if 2*h.val+a.val+k.val≤q+2 then
        ∑p:SlotPattern k.val,∑z:RootCuspAssignments p g h.val a.val (n:=n),
          ∑e:Fin r≃Fin (Fintype.card p.Edge),
            (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e).volumeProduct G x.val*
              rootAverage M (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
                (allocated_descriptor_stable p g h.val z.val e) (root p) x f T
      else 0 :=by
  let weight(o:Top.Orbit g n r)(c:Fin (Top.cut o).components):ℝ:=
    (Top.cut o).volumeProduct G x.val*rootAverage M (Top.cut o) (Top.cut_stable o) c x f T
  let inst(o:Top.Orbit g n r)(k h a:ℕ)(p:SlotPattern k):Fintype (TypedMatching (Top.cut o) p h a):=
    typedMatchingFintype (Top.cut o) p g h a (Top.cut_euler o) (Top.cut_stable o)
  let inM(o:Top.Orbit g n r)(k:ℕ)(c:Fin (Top.cut o).components)(p:SlotPattern k):
      Fintype (NominalMatching (Top.cut o) c p):=
    allocationNominalMatchingFintype (Top.cut o) c p g (Top.cut_euler o) (Top.cut_stable o)
  let F(o:Top.Orbit g n r)(k h a:Fin (q+3)):ℝ:=
    ∑c:Fin (Top.cut o).components,
      if (Top.cut o).genus c=h.val ∧cuspCount (Top.cut o) c=a.val ∧2*h.val+a.val+k.val≤q+2 then
        patternRootValue (Top.cut o) c g (Top.cut_euler o) (Top.cut_stable o) k.val (weight o c) else 0
  have hflat(o:Top.Orbit g n r)(k h a:Fin (q+3)):
      F o k h a=
      if 2*h.val+a.val+k.val≤q+2 then
        ∑p:SlotPattern k.val,∑A:TypedMatching (Top.cut o) p h.val a.val,weight o A.1 else 0:=by
    by_cases hb:2*h.val+a.val+k.val≤q+2
    · simp only [F,hb,and_true,ite_true]
      unfold patternRootValue
      dsimp only
      calc
        _ = ∑c:Fin (Top.cut o).components,∑p:SlotPattern k.val,
            if (Top.cut o).genus c=h.val ∧cuspCount (Top.cut o) c=a.val then
              ∑_A:NominalMatching (Top.cut o) c p,weight o c else 0:=by
          apply Finset.sum_congr rfl
          intro c _hc
          by_cases ht:(Top.cut o).genus c=h.val ∧cuspCount (Top.cut o) c=a.val
          · simp only [ite_eq_left ht]
          · simp only [ite_eq_right ht,Finset.sum_const_zero]
        _ = ∑p:SlotPattern k.val,∑c:Fin (Top.cut o).components,
            if (Top.cut o).genus c=h.val ∧cuspCount (Top.cut o) c=a.val then
              ∑_A:NominalMatching (Top.cut o) c p,weight o c else 0:=Finset.sum_comm
        _ = _ :=by
          apply Finset.sum_congr rfl
          intro p _hp
          exact flat_root_type_matching_sum (Top.cut o) p g h.val a.val
            (Top.cut_euler o) (Top.cut_stable o) (weight o)
    · simp only [F,hb,and_false,ite_false,Finset.sum_const_zero]
  have he:(∑o:Top.Orbit g n r,(Top.coefficient o).toReal*
        rootTypeExpandedValue (Top.cut o) g (Top.cut_euler o) (Top.cut_stable o) q (weight o))=
      ∑k:Fin (q+3),(k.val.factorial:ℝ)⁻¹*∑h:Fin (q+3),∑a:Fin (q+3),
        ∑o:Top.Orbit g n r,(Top.coefficient o).toReal*F o k h a:=by
    exact reorder_source_index_sum q (fun o:Top.Orbit g n r=>(Top.coefficient o).toReal)
      (fun k=>(k.val.factorial:ℝ)⁻¹) F
  refine he.trans ?_
  apply Finset.sum_congr rfl
  intro k _hk
  congr 1
  apply Finset.sum_congr rfl
  intro h _hh
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases hb:2*h.val+a.val+k.val≤q+2
  · rw [ite_eq_left hb]
    simp_rw [hflat,ite_eq_left hb]
    calc
      _ = ∑p:SlotPattern k.val,∑o:Top.Orbit g n r,(Top.coefficient o).toReal*
          ∑A:TypedMatching (Top.cut o) p h.val a.val,weight o A.1:=by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      _ = _ :=by
        apply Finset.sum_congr rfl
        intro p _hp
        have hk:1≤k.val:=by
          obtain ⟨b,hb⟩:=p.hasExterior
          obtain ⟨i,_hi⟩:=p.block_nonempty b hb
          have hki:=i.isLt
          omega
        exact actual_typed_orbital_class_sum W0 Slices M N Top p g h.val a.val hk x f T B hf
  · simp_rw [hflat,ite_eq_right hb, mul_zero,Finset.sum_const_zero]

end WP.V5.OrbitalBoundedClass
