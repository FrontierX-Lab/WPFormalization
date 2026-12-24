import Papers.WP.Proof.Local.TwoCarrierTypedSupport.WindowCatalogue
import Papers.WP.Proof.Local.TwoCarrierTypedSupport.PhysicalSum
import Papers.WP.Proof.Local.PairCutCover.Bounds

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedSupport
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.GlobalPairWindows WP.V5.Stage1.PairTypedChild
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance typedAllWindowsDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance typedAllWindowsFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) {W : ℝ}
  (M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ) (R S : ℝ) (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞)


/-- Arbitrary order weights pass through the actual all-Window catalogue
reindex. The source order is fixed by its catalogue, not selected separately. -/
theorem actual_typed_weighted_ordered_pair_cut_sum (v : ℕ→ℝ≥0∞) :
    (∑'r : ℕ,v r*∑'s : Window B r W,typedWindowPairSum B hc h l beta M k1 k2 typeGenus typeCusps R S j k f q ⟨r,s⟩)=
      ∑'F : ShortCatalogue B W,(F.val.card.factorial : ℝ≥0∞)*
        (v F.val.card*typedCataloguePairSum B hc l beta F h M k1 k2 typeGenus typeCusps R S j k f q):=by
  calc
    _=∑'s : AllWindows B W,v s.1*typedWindowPairSum B hc h l beta M k1 k2 typeGenus typeCusps R S j k f q s:=by
      simp_rw [←ENNReal.tsum_mul_left]
      exact (ENNReal.tsum_sigma' (fun s : AllWindows B W=>v s.1*typedWindowPairSum B hc h l beta M k1 k2 typeGenus typeCusps R S j k f q s)).symm
    _=∑'F : ShortCatalogue B W,∑'s : CatalogueFibre B W F,
        v s.val.1*typedWindowPairSum B hc h l beta M k1 k2 typeGenus typeCusps R S j k f q s.val:=by
      refine (ENNReal.tsum_fiberwise (fun s : AllWindows B W=>
        v s.1*typedWindowPairSum B hc h l beta M k1 k2 typeGenus typeCusps R S j k f q s)
        (windowCatalogueOf B W)).symm.trans ?_
      apply tsum_congr
      intro F
      let e : ↥(windowCatalogueOf B W ⁻¹' {F})≃CatalogueFibre B W F:=
        {toFun:=fun s=>⟨s.val,by simpa only [Set.mem_preimage,Set.mem_singleton_iff] using s.property⟩
         invFun:=fun s=>⟨s.val,by simpa only [Set.mem_preimage,Set.mem_singleton_iff] using s.property⟩
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl}
      exact e.tsum_eq (fun s : CatalogueFibre B W F=>
        v s.val.1*typedWindowPairSum B hc h l beta M k1 k2 typeGenus typeCusps R S j k f q s.val)
    _=_:=by
      apply tsum_congr
      intro F
      have he:=(catalogueFibreSigmaEquiv B W F).trans (sigmaCatalogueFibreEquiv B W F)
      let : Finite (CatalogueFibre B W F):=Finite.of_equiv (WindowsOverCatalogue B F) he.symm
      let : Fintype (CatalogueFibre B W F):=Fintype.ofFinite _
      calc
        _=∑'s : CatalogueFibre B W F,v F.val.card*typedCataloguePairSum B hc l beta F h M k1 k2 typeGenus typeCusps R S j k f q:=by
          apply tsum_congr
          intro s
          have hr : s.val.1=F.val.card:=(windowCatalogue_card B s.val.2).symm.trans
            (congrArg Finset.card (congrArg Subtype.val s.property))
          rw [hr]
          exact congrArg (fun z:ℝ≥0∞=>v F.val.card*z)
            (typed_window_eq_catalogue B hc l beta F h M k1 k2 typeGenus typeCusps R S j k f q
              ⟨s.val.2,congrArg Subtype.val s.property⟩)
        _=_:=by
          rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
            ←Nat.card_eq_fintype_card,all_window_catalogue_fibre_card B W F]

/-- EXACT inverse edge-factorial cancellation over ALL original curve
orders. Empty catalogues/order zero remain in the statement. No half-factor,
slot-factor or automorphism index is inserted into this ordered-pair sum. -/
theorem actual_typed_inverse_factorial_ordered_pair_cut_sum :
    (∑'r : ℕ,(r.factorial : ℝ≥0∞)⁻¹*
      ∑'s : Window B r W,typedWindowPairSum B hc h l beta M k1 k2 typeGenus typeCusps R S j k f q ⟨r,s⟩)=
      ∑'F : ShortCatalogue B W,typedCataloguePairSum B hc l beta F h M k1 k2 typeGenus typeCusps R S j k f q:=by
  rw [actual_typed_weighted_ordered_pair_cut_sum]
  apply tsum_congr
  intro F
  rw [←mul_assoc,ENNReal.mul_inv_cancel
    (by exact_mod_cast Nat.factorial_ne_zero F.val.card)
    (ENNReal.natCast_ne_top _),one_mul]

/-- The original ALL-edge incidence and individual two-root complexity
caps force a finite ACTUAL cut order. This vanishing does not use an
artificial box or discard any seam/loop incidence. -/
theorem typed_window_zero_of_order_large (r : ℕ) (s : Window B r W)
    (hr : 2*(M+2)<r) : typedWindowPairSum B hc h l beta M k1 k2 typeGenus typeCusps R S j k f q ⟨r,s⟩=0:=by
  unfold typedWindowPairSum
  apply Finset.sum_eq_zero
  intro roots _hroot
  by_cases ht:Condition (descriptor B hc l beta s) M k1 k2 typeGenus typeCusps roots
  · exact False.elim (Nat.not_le_of_gt hr (PairCutCover.eligible_edge_bound
      (descriptor B hc l beta s) roots ht.2.1))
  · exact ite_eq_right ht

/-- The inverse-factorial all-Window sum is a literal finite sum of the
original orders, through the actual edge budget 2(M+2), inclusive. -/
theorem actual_typed_inverse_factorial_ordered_pair_cut_sum_finite :
    (∑r∈Finset.range (2*(M+2)+1),(r.factorial : ℝ≥0∞)⁻¹*
      ∑'s : Window B r W,typedWindowPairSum B hc h l beta M k1 k2 typeGenus typeCusps R S j k f q ⟨r,s⟩)=
      ∑'F : ShortCatalogue B W,typedCataloguePairSum B hc l beta F h M k1 k2 typeGenus typeCusps R S j k f q:=by
  rw [←actual_typed_inverse_factorial_ordered_pair_cut_sum B hc h l beta M k1 k2 typeGenus typeCusps R S j k f q]
  symm
  apply tsum_eq_sum
  intro r hr
  have hh : 2*(M+2)<r:=by
    have hh : 2*(M+2)+1≤r:=by simpa only [Finset.mem_range,not_lt] using hr
    omega
  simp_rw [typed_window_zero_of_order_large B hc h l beta M k1 k2 typeGenus typeCusps R S j k f q r _ hh]
  simp

end WP.V5.Stage1.PairTypedSupport
