import Papers.WP.Proof.Local.ActualCutComponentFamily.Family

/-! The selected markings refer to the true ORIGINAL ambient cusp labels
and every formal boundary side, including both half-sides of a loop. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe uB vB
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutComponentFamily
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.CutCoreDictionary
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance labelLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance labelLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {k n:ℕ} (κ:Fin k→Classes.Primitive l.group) (hi:Function.Injective κ)
  (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (beta:Fin n≃ParabolicCuspClass l.group)

/-- No alternate cusp label bijection is chosen inside the marking. -/
theorem component_cusp_labels (c:Fin (cutData B hc l κ hi hs hd beta).components)
    (j:Fin (pieceAt B hc l κ hi hs hd beta c).model.cusps) :
    beta (cuspEquiv B hc l κ hi hs hd beta c j).val=
      finiteCutCuspClassMap l.group (MarkedCut.orderedCut l.group κ)
        (componentPoint B hc l κ hi hs hd beta c) (GlobalFactory.lift_mem l.group _ _)
        (peripheralCuspClass (componentGroup B hc h l κ hi hs hd beta c)
          (componentLift B h l (MarkedCut.orderedCut l.group κ) (componentPoint B hc l κ hi hs hd beta c))
          (componentCusps B hc h l κ hi hs hd beta c) j) := by
  let F:=MarkedCut.orderedCut l.group κ
  let hS:=MarkedCut.orderedCut_simple l.group κ hs
  let hD:=MarkedCut.orderedCut_disjoint l.group κ hd
  let v:=(MarkedCut.componentEquiv l.group κ hi hs hd (source_lift_finite_area B.surface hc l) beta).symm c
  let z:=GlobalFactory.lift l.group F v
  let lH:=componentLift B h l F z
  let : DiscreteTopology lH.group:=inferInstanceAs (DiscreteTopology (pieceGroup l.group F z))
  let : IsCancelSMul lH.group ℍ:=inferInstanceAs (IsCancelSMul (pieceGroup l.group F z) ℍ)
  have he:=nativePeripheral_class (componentGroup B hc h l κ hi hs hd beta c) lH
    (GlobalFactory.intrinsicCuspIndex l.group F hS hD (source_lift_finite_area B.surface hc l) v) j
  exact (cusp_label_class B hc l κ hi hs hd beta c j).trans
    (congrArg (finiteCutCuspClassMap l.group F z (GlobalFactory.lift_mem l.group F v)) he.symm)

/-- EVERY source-native physical period, with formal side multiplicity. -/
theorem component_boundary_periods (c:Fin (cutData B hc l κ hi hs hd beta).components)
    (j:Fin (pieceAt B hc l κ hi hs hd beta c).model.boundaries) :
    (componentBoundaries B hc h l κ hi hs hd beta c).lengths j=
      sourceEdgeLengths B hc l κ (halfSideEquiv B hc l κ hi hs hd beta c j).val.1 := by
  have hlen:=nativeBoundary_lengths B hc h l (MarkedCut.orderedCut l.group κ)
    (MarkedCut.orderedCut_simple l.group κ hs) (MarkedCut.orderedCut_disjoint l.group κ hd)
    (componentPoint B hc l κ hi hs hd beta c) (GlobalFactory.lift_mem l.group _ _) j
  exact hlen.trans (slot_period B hc l κ hi hs hd beta c j)

theorem component_slot_label (c:Fin (cutData B hc l κ hi hs hd beta).components)
    (j:Fin (pieceAt B hc l κ hi hs hd beta c).model.boundaries) :
    sourceSlotEquiv B hc l κ hi hs hd beta c
      (Fin.natAdd (pieceAt B hc l κ hi hs hd beta c).model.cusps j)=
      (@Fintype.equivFin ((cutData B hc l κ hi hs hd beta).Boundary c)
        (MulticurveCutData.instFintypeBoundary _ c))
        (Sum.inr (halfSideEquiv B hc l κ hi hs hd beta c j)) := by
  simp only [sourceSlotEquiv,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply,Sum.map_inr]
  rfl

theorem component_cusp_slot (c:Fin (cutData B hc l κ hi hs hd beta).components)
    (j:Fin (pieceAt B hc l κ hi hs hd beta c).model.cusps) :
    sourceSlotEquiv B hc l κ hi hs hd beta c
      (Fin.castAdd (pieceAt B hc l κ hi hs hd beta c).model.boundaries j)=
      (@Fintype.equivFin ((cutData B hc l κ hi hs hd beta).Boundary c)
        (MulticurveCutData.instFintypeBoundary _ c))
        (Sum.inl (cuspEquiv B hc l κ hi hs hd beta c j)) := by
  simp only [sourceSlotEquiv,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply,Sum.map_inl]
  rfl

/-- The input physical edge vector and its one Jacobian are unchanged. -/
theorem component_physical_edge (i:Fin k) : sourceEdgeLengths B hc l κ i=Classes.length l.group (κ i) := by
  have he:=primitiveEquiv_length B.surface hc B.curves l
    ((primitiveEquiv B.surface hc B.curves l).symm (κ i))
  rw [Equiv.apply_symm_apply] at he
  exact he.symm
end WP.V5.CutComponentFamily
