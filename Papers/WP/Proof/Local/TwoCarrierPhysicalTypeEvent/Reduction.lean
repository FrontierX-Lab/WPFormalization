import Papers.WP.Proof.Local.TwoCarrierPhysicalTypeEvent.Caps

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators
namespace WP.V5.Stage1.PairTypeEvent
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance typeReductionDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance typeReductionFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) {W : ℝ}

open WP.V5.Stage1.PhysicalPairCut

open WP.V5.Stage1.PairTypedChild WP.V5.Stage1.PairTypedSupport WP.V5.Stage1.PairFixedTypes
open WP.V5.Local.CutSlot

open WP.V5.Stage1.GlobalPairWindows WP.V5.Stage1.DisjointSourceWindow WP.V5.WindowRecords

/-- On original nonzero physical fibres, the geometry-only type event
implies the original source-window/root-budget event. BOTH restrictions
are derived from the same actual frame windows and actual piece geometry. -/
theorem bare_implies_represented_of_nonzero (k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)
    (P Q:SupportingPieceClassics B hc)(YZ:CarrierImage B hc P×CarrierImage B hc Q)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)(q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q)
    (hn:physicalProduct B hc h P Q R S j k f q YZ≠0)
    (hBare:BarePhysicalPairType B hc l beta k1 k2 typeGenus typeCusps P Q YZ):
    TypedRepresentedPhysicalPair (W:=pairCurveWindow R S j k) B hc l beta
      (pairRootCap R S j k) k1 k2 typeGenus typeCusps P Q YZ:=by
  obtain ⟨r,kappa,hi,hs,hd,roots,hRoots,hCover,hMatches,hk1,hk2,hImages⟩:=hBare
  have hEligible:=nonzero_physical_root_eligible B hc l beta kappa hi hs hd h roots hRoots hCover
    P Q YZ hImages R S hR hS j k f hf q hq hn
  have hPair:PhysicalPairInCut B hc l beta kappa hi hs hd (pairRootCap R S j k) P Q YZ:=
    ⟨⟨roots,hEligible⟩,hImages⟩
  have hDisj:=physicalPairInCut_disjoint B hc l beta kappa hi hs hd (pairRootCap R S j k) P Q YZ hPair
  obtain ⟨F,hF⟩:=nonzero_original_disjoint_pair_represented B hc h l beta R S j k f q P Q
    hR hS hf hq YZ hDisj hn
  have hUnion:=physical_pair_in_cut_catalogue_eq B hc l beta kappa hi hs hd
    (pairRootCap R S j k) P Q YZ hPair
  have hFUnion:=catalogue_association_eq_union B hc l beta (pairRootCap R S j k) P Q F YZ hF
  have hSource:F.val=Finset.univ.image (sourceCurve B hc l kappa):=hFUnion.trans hUnion
  have hCuts:MarkedCut.orderedCut l.group kappa=MarkedCut.orderedCut l.group (nativeEdges B hc l F.val):=by
    have hh:(Finset.univ.image kappa)=F.val.image (primitiveEquiv B.surface hc B.curves l):=by
      calc
        _=(Finset.univ.image (sourceCurve B hc l kappa)).image (primitiveEquiv B.surface hc B.curves l):=by
          rw [Finset.image_image]
          apply Finset.image_congr
          intro i _hi
          exact (Equiv.apply_symm_apply (primitiveEquiv B.surface hc B.curves l) (kappa i)).symm
        _=_:=congrArg (fun C=>C.image (primitiveEquiv B.surface hc B.curves l)) hSource.symm
    exact hh.trans (catalogue_native_cut B hc l F.val).symm
  let e:=rootEquiv B hc l beta kappa hi hs hd
    (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
    (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) hCuts
  have hCond:Condition (cutData B hc l kappa hi hs hd beta) (pairRootCap R S j k)
      k1 k2 typeGenus typeCusps roots:=⟨hMatches,hEligible,hk1,hk2⟩
  have hTransport:Condition (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
      (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta)
      (pairRootCap R S j k) k1 k2 typeGenus typeCusps (fun i=>e (roots i)):=
    (condition_same_cut B hc l beta kappa hi hs hd
      (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
      (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2)
      hCuts (pairRootCap R S j k) k1 k2 typeGenus typeCusps roots).mp hCond
  have hPiece(c:Fin (cutData B hc l kappa hi hs hd beta).components):
      childImage B hc l beta kappa hi hs hd c=
        childImage B hc l beta (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
          (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) (e c):=
    congrArg (fun Q:IntrinsicPiece B=>Q.point '' intrinsicInterior Q.model)
      (pieceAt_rootEquiv B hc l beta kappa hi hs hd
        (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
        (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) hCuts c)
  exact ⟨F,⟨fun i=>e (roots i),hTransport.2.1⟩,
    ⟨hImages.1.trans (hPiece (roots 0)),hImages.2.trans (hPiece (roots 1))⟩,hTransport⟩

end WP.V5.Stage1.PairTypeEvent
