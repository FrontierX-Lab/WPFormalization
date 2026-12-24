import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.Catalogue

/-! Genuine edge orderings of every physical catalogue. AH root values
are constant under the true whole-piece/root transport, so the exact
factorial cancellation retains every variable weight and ordered root. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHPairWindows
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.GlobalPairWindows WP.V5.AHCommonMinimum WP.V5.AHPairCut
open WP.V5.WindowRecords WP.V5.RootedWindows WP.V5.BoundedCodes
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
local instance orderingPairDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance orderingPairFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) {W:ℝ}
  (Mcap:ℕ) (f q:ℝ→ℝ) (T S:ℝ)

/-- Arbitrary order weights reindex over the ACTUAL short catalogues.
The source order is exactly the physical catalogue card, and each actual
root weight is retained. Empty catalogues and order zero are included. -/
theorem actual_weighted_orbital_pair_orderings (v:ℕ→ℝ≥0∞):
    (∑'r:ℕ,v r*∑'s:Window B r W,windowPairOrbitalSum B hc l beta s Mcap f q T S)=
      ∑'F:ShortCatalogue B W,(F.val.card.factorial:ℝ≥0∞)*
        (v F.val.card*cataloguePairOrbitalSum B hc l beta F Mcap f q T S):=by
  calc
    _=∑'s:AllWindows B W,v s.1*windowPairOrbitalSum B hc l beta s.2 Mcap f q T S:=by
      simp_rw [←ENNReal.tsum_mul_left]
      exact (ENNReal.tsum_sigma' (fun s:AllWindows B W=>
        v s.1*windowPairOrbitalSum B hc l beta s.2 Mcap f q T S)).symm
    _=∑'F:ShortCatalogue B W,∑'s:CatalogueFibre B W F,
        v s.val.1*windowPairOrbitalSum B hc l beta s.val.2 Mcap f q T S:=by
      refine (ENNReal.tsum_fiberwise (fun s:AllWindows B W=>
        v s.1*windowPairOrbitalSum B hc l beta s.2 Mcap f q T S)
        (windowCatalogueOf B W)).symm.trans ?_
      apply tsum_congr
      intro F
      let e:↥(windowCatalogueOf B W ⁻¹' {F})≃CatalogueFibre B W F:=
        {toFun:=fun s=>⟨s.val,by simpa only [Set.mem_preimage,Set.mem_singleton_iff] using s.property⟩
         invFun:=fun s=>⟨s.val,by simpa only [Set.mem_preimage,Set.mem_singleton_iff] using s.property⟩
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl}
      exact e.tsum_eq (fun s:CatalogueFibre B W F=>
        v s.val.1*windowPairOrbitalSum B hc l beta s.val.2 Mcap f q T S)
    _=_:=by
      apply tsum_congr
      intro F
      have he:=(catalogueFibreSigmaEquiv B W F).trans (sigmaCatalogueFibreEquiv B W F)
      let :Finite (CatalogueFibre B W F):=Finite.of_equiv (WindowsOverCatalogue B F) he.symm
      let :Fintype (CatalogueFibre B W F):=Fintype.ofFinite _
      calc
        _=∑'s:CatalogueFibre B W F,v F.val.card*cataloguePairOrbitalSum B hc l beta F Mcap f q T S:=by
          apply tsum_congr
          intro s
          have hr:s.val.1=F.val.card:=(windowCatalogue_card B s.val.2).symm.trans
            (congrArg Finset.card (congrArg Subtype.val s.property))
          have hw:=window_pair_orbital_eq_catalogue B hc l beta F
            ⟨s.val.2,congrArg Subtype.val s.property⟩ Mcap f q T S
          exact congrArg₂ (fun x y:ℝ≥0∞=>x*y) (congrArg v hr) hw
        _=_:=by
          rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
            ←Nat.card_eq_fintype_card,all_window_catalogue_fibre_card B W F]

/-- Exact inverse edge-factorial cancellation. These are ordered carrier
pairs; no 1/2, slot factorial or automorphism index belongs in this step. -/
theorem actual_inverse_factorial_orbital_pair_orderings:
    (∑'r:ℕ,(r.factorial:ℝ≥0∞)⁻¹*
      ∑'s:Window B r W,windowPairOrbitalSum B hc l beta s Mcap f q T S)=
      ∑'F:ShortCatalogue B W,cataloguePairOrbitalSum B hc l beta F Mcap f q T S:=by
  rw [actual_weighted_orbital_pair_orderings]
  apply tsum_congr
  intro F
  rw [←mul_assoc,ENNReal.mul_inv_cancel
    (by exact_mod_cast Nat.factorial_ne_zero F.val.card) (ENNReal.natCast_ne_top _),one_mul]

end WP.V5.AHPairWindows
