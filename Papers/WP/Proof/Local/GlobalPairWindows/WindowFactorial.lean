import Papers.WP.Proof.Local.GlobalPairWindows.Eligibility
import Papers.WP.Proof.Local.ActualWindowRecords.Factorial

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
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) {W : ℝ} (F : ShortCatalogue B W)

/-- Every original Window over the SAME arbitrary actual short catalogue,
without the one-root star constraint. -/
abbrev WindowsOverCatalogue := {s : Window B F.val.card W//windowCatalogue B s=F.val}

/-- Equality of the true geometric cuts, independently of their ordering. -/
theorem catalogue_window_cut_eq (s : {s : Window B r W//windowCatalogue B s=F.val}) :
    MarkedCut.orderedCut l.group (nativeEdges B hc l F.val)=MarkedCut.orderedCut l.group (nativeTuple B hc l s.val):=by
  rw [catalogue_native_cut,window_native_cut,s.property]

/-- The exact finite eligible ORDERED root-pair equivalence over an
arbitrary physical catalogue. Root order is retained through the actual
geometric component transport. -/
def windowPairEquiv (s : {s : Window B r W//windowCatalogue B s=F.val}) (M : ℕ) :
    {roots : Fin 2→Fin (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta).components//
      PairCutCover.Eligible (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta) M roots}≃
    {roots : Fin 2→Fin (descriptor B hc l beta s.val).components//
      PairCutCover.Eligible (descriptor B hc l beta s.val) M roots}:=
  Equiv.subtypeEquiv
    (Equiv.piCongrRight (fun _=>rootEquiv B hc l beta (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2)
      (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val)
      (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val)
      (catalogue_window_cut_eq B hc l F s)))
    (fun roots=>pair_eligible_rootEquiv B hc l beta (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2)
      (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val)
      (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val)
      (catalogue_window_cut_eq B hc l F s) M roots)

/-- Actual NN products agree at the transported ordered roots, not merely
at equal genus/cusp tags or equal open images. -/
theorem window_pair_value (h : DeckRegularity B.surface) (s : {s : Window B r W//windowCatalogue B s=F.val}) (M : ℕ)
    (roots : {roots : Fin 2→Fin (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta).components//
      PairCutCover.Eligible (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta) M roots})
    (R S : ℝ) (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞) :
    actualFibre R j f (actualComponentCoreGroup B hc h l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta (roots.val 0))*
      actualFibre S k q (actualComponentCoreGroup B hc h l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta (roots.val 1))=
      actualFibre R j f (actualComponentCoreGroup B hc h l
        (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val)
        (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val) beta
        ((windowPairEquiv B hc l beta F s M roots).val 0))*
      actualFibre S k q (actualComponentCoreGroup B hc h l
        (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val)
        (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val) beta
        ((windowPairEquiv B hc l beta F s M roots).val 1)):=by
  exact congrArg₂ (fun x y : ℝ≥0∞=>x*y)
    (congrArg (actualFibre R j f) (actual_group_rootEquiv B hc l beta (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2)
      (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val)
      (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val)
      (catalogue_window_cut_eq B hc l F s) h (roots.val 0)))
    (congrArg (actualFibre S k q) (actual_group_rootEquiv B hc l beta (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2)
      (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val)
      (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val)
      (catalogue_window_cut_eq B hc l F s) h (roots.val 1)))

/-- The ALL ordered eligible-root sum is the SAME actual native NN
product sum for every original edge enumeration of this catalogue. -/
theorem window_pair_root_sum (h : DeckRegularity B.surface) (M : ℕ) (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞) (s : {s : Window B r W//windowCatalogue B s=F.val}) :
    (∑'roots : {roots : Fin 2→Fin (descriptor B hc l beta s.val).components//PairCutCover.Eligible (descriptor B hc l beta s.val) M roots},actualFibre R j f (actualComponentCoreGroup B hc h l (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val) (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val) beta (roots.val 0))*actualFibre S k q (actualComponentCoreGroup B hc h l (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val) (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val) beta (roots.val 1)))=∑'roots : {roots : Fin 2→Fin (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta).components//PairCutCover.Eligible (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta) M roots},actualFibre R j f (actualComponentCoreGroup B hc h l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta (roots.val 0))*actualFibre S k q (actualComponentCoreGroup B hc h l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta (roots.val 1)):=by
  let e:=windowPairEquiv B hc l beta F s M
  rw [←e.tsum_eq]
  apply tsum_congr
  intro roots
  exact (window_pair_value B hc l beta F h s M roots R S j k f q).symm

/-- EXACT original r! factor for actual TWO-root NN products, with root
order, loop germs and shared seams retained. This is edge enumeration only;
no stabilizer/slot factor or WP estimate is assumed. -/
theorem actual_pair_edge_factorial (h : DeckRegularity B.surface) (M : ℕ) (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞) :
    (∑'s : WindowsOverCatalogue B F,∑'roots : {roots : Fin 2→Fin (descriptor B hc l beta s.val).components//PairCutCover.Eligible (descriptor B hc l beta s.val) M roots},actualFibre R j f (actualComponentCoreGroup B hc h l (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val) (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val) beta (roots.val 0))*actualFibre S k q (actualComponentCoreGroup B hc h l (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val) (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val) beta (roots.val 1)))=
      (F.val.card.factorial : ℝ≥0∞)*(∑'roots : {roots : Fin 2→Fin (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta).components//PairCutCover.Eligible (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta) M roots},actualFibre R j f (actualComponentCoreGroup B hc h l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta (roots.val 0))*actualFibre S k q (actualComponentCoreGroup B hc h l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta (roots.val 1))):=by
  simp_rw [window_pair_root_sum B hc l beta F h M R S j k f q]
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Nat.card_eq_fintype_card,show Nat.card (WindowsOverCatalogue B F)=F.val.card.factorial from
      actual_window_catalogue_fibre_card B F rfl]

end WP.V5.Stage1.GlobalPairWindows
