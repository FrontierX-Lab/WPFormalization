import Papers.WP.Proof.Local.GlobalPairWindows.AllWindows

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators
namespace WP.V5.Stage1.GlobalPairWindows
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) {W : ℝ}
  (M : ℕ) (R S : ℝ) (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞)

/-- Literal actual ordered-child-pair sum on an original curve Window. -/
def windowPairSum (s : AllWindows B W) : ℝ≥0∞:=∑'roots : {roots : Fin 2→Fin (descriptor B hc l beta s.2).components//PairCutCover.Eligible (descriptor B hc l beta s.2) M roots},actualFibre R j f (actualComponentCoreGroup B hc h l (nativeTuple B hc l s.2) (nativeTuple_injective B hc l s.2) (nativeTuple_simple B hc l s.2) (nativeTuple_disjoint B hc l s.2) beta (roots.val 0))*actualFibre S k q (actualComponentCoreGroup B hc h l (nativeTuple B hc l s.2) (nativeTuple_injective B hc l s.2) (nativeTuple_simple B hc l s.2) (nativeTuple_disjoint B hc l s.2) beta (roots.val 1))

/-- The SAME actual two-root sum at the canonical enumeration of its
physical curve catalogue. The actual component groups remain explicit. -/
def cataloguePairSum (F : ShortCatalogue B W) : ℝ≥0∞:=∑'roots : {roots : Fin 2→Fin (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta).components//PairCutCover.Eligible (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta) M roots},actualFibre R j f (actualComponentCoreGroup B hc h l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta (roots.val 0))*actualFibre S k q (actualComponentCoreGroup B hc h l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta (roots.val 1))

/-- True geometric reindexing identifies the values for ANY actual arity. -/
theorem windowPairSum_eq_cataloguePairSum (F : ShortCatalogue B W) (s : AllWindows B W)
    (hs : windowCatalogueOf B W s=F) :
    windowPairSum B hc h l beta M R S j k f q s=cataloguePairSum B hc h l beta M R S j k f q F:=by
  exact window_pair_root_sum B hc l beta F h M R S j k f q ⟨s.2,congrArg Subtype.val hs⟩

/-- The ALL-order actual source-cut sum has EXACT original edge factorial
multiplicity over every physical catalogue. No star, test regularity,
finite-mass, probabilistic or WP hypothesis is introduced. -/
theorem actual_all_ordered_pair_cut_sum :
    (∑'r : ℕ,∑'s : Window B r W,windowPairSum B hc h l beta M R S j k f q ⟨r,s⟩)=
      ∑'F : ShortCatalogue B W,(F.val.card.factorial : ℝ≥0∞)*
        cataloguePairSum B hc h l beta M R S j k f q F:=by
  calc
    _=∑'s : AllWindows B W,windowPairSum B hc h l beta M R S j k f q s:=
      (ENNReal.tsum_sigma' _).symm
    _=∑'F : ShortCatalogue B W,∑'s : CatalogueFibre B W F,
        windowPairSum B hc h l beta M R S j k f q s.val:=by
      refine (ENNReal.tsum_fiberwise (windowPairSum B hc h l beta M R S j k f q)
        (windowCatalogueOf B W)).symm.trans ?_
      apply tsum_congr
      intro F
      let e : ↥(windowCatalogueOf B W ⁻¹' {F})≃CatalogueFibre B W F:=
        {toFun:=fun s=>⟨s.val,by simpa only [Set.mem_preimage,Set.mem_singleton_iff] using s.property⟩
         invFun:=fun s=>⟨s.val,by simpa only [Set.mem_preimage,Set.mem_singleton_iff] using s.property⟩
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl}
      exact e.tsum_eq (fun s : CatalogueFibre B W F=>
        windowPairSum B hc h l beta M R S j k f q s.val)
    _=_:=by
      apply tsum_congr
      intro F
      have he:=(catalogueFibreSigmaEquiv B W F).trans (sigmaCatalogueFibreEquiv B W F)
      let : Finite (CatalogueFibre B W F):=Finite.of_equiv (WindowsOverCatalogue B F) he.symm
      let : Fintype (CatalogueFibre B W F):=Fintype.ofFinite _
      calc
        _=∑'s : CatalogueFibre B W F,cataloguePairSum B hc h l beta M R S j k f q F:=by
          apply tsum_congr
          intro s
          exact windowPairSum_eq_cataloguePairSum B hc h l beta M R S j k f q F s.val s.property
        _=_:=by
          rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
            ←Nat.card_eq_fintype_card,all_window_catalogue_fibre_card B W F]

end WP.V5.Stage1.GlobalPairWindows
