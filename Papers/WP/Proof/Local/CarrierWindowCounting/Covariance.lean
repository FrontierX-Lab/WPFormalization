import Papers.WP.Proof.Local.RootedWindowBijection.Bijection
import Papers.WP.Proof.Local.BoundedCarrierCounting.Counts

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.CarrierWindowCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.V5.RootedWindows WP.V5.CutSupport
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CarrierCount WP.V5.Stage1.BoundedCarrierCount
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance countDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance countFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n r : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) {W : ℝ}

/-- Eligibility of the ORIGINAL ordered geometric root agrees with the
PREASSIGNED actual record across Higher's genuine global inverse map.
No root is replaced by another small root and no root-invariance field. -/
theorem eligible_from_unlabelled (M : ℕ) (a : UnlabelledWindow B hc l beta r W) :
    (fromUnlabelled B hc l beta a).2.val ∈
        eligibleRoots (descriptor B hc l beta (fromUnlabelled B hc l beta a).1) M ↔
      a.1.root ∈ eligibleRoots
        (recordDescriptor B hc l a.1.catalogue a.1.simple a.1.disjoint beta) M := by
  have hh := actual_window_legitimate_iff B hc l beta a.1 a.2.val a.2.property M
  change windowRootOverRecord B hc l beta a.1 a.2.val a.2.property ∈
    eligibleRoots (descriptor B hc l beta a.2.val) M ↔ _
  refine (mem_eligibleRoots (descriptor B hc l beta a.2.val) M _).trans ?_
  refine Iff.trans ?_ (mem_eligibleRoots
    (recordDescriptor B hc l a.1.catalogue a.1.simple a.1.disjoint beta) M a.1.root).symm
  simpa only [legitimateRoot,and_comm] using hh

/-- Pointwise indicator equality needed for the CONSTANT actual root count;
it reuses both inverse laws of the existing actualRootedWindowEquiv. -/
theorem eligible_to_unlabelled (M : ℕ) (a : OrderedRoot B hc l beta r W) :
    a.2.val ∈ eligibleRoots (descriptor B hc l beta a.1) M ↔
      (toUnlabelled B hc l beta a).1.root ∈ eligibleRoots
        (recordDescriptor B hc l (toUnlabelled B hc l beta a).1.catalogue
          (toUnlabelled B hc l beta a).1.simple
          (toUnlabelled B hc l beta a).1.disjoint beta) M := by
  have hh := eligible_from_unlabelled B hc l beta M (toUnlabelled B hc l beta a)
  rw [fromUnlabelled_toUnlabelled] at hh
  exact hh

/-- Constant observable version of the exact r! equality-fibre theorem.
It counts actual Window labellings, not a geometric fibre statistic. -/
theorem actual_record_window_weight (q : StarRecord B hc l beta) (V : ℝ≥0∞) :
    (∑'_s : {s : Window B r W // windowCatalogue B s=q.catalogue}, V) =
      if q.catalogue.card=r ∧ q.catalogue⊆B.curves.short W then
        (r.factorial : ℝ≥0∞)*V else 0 := by
  by_cases he : q.catalogue.card=r ∧ q.catalogue⊆B.curves.short W
  · rw [ite_eq_left he,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ←Nat.card_eq_fintype_card]
    have hh := actual_window_catalogue_fibre_card B
      ⟨q.catalogue,he.2,q.simple,q.disjoint⟩ he.1
    rw [hh]
  · let : IsEmpty {s : Window B r W // windowCatalogue B s=q.catalogue} := ⟨by
      intro s
      apply he
      exact ⟨(congrArg Finset.card s.property).symm.trans (windowCatalogue_card B s.val),
        by rw [←s.property];exact window_catalogue_short B s.val⟩⟩
    rw [ite_eq_right he]
    simp

end WP.V5.Stage1.CarrierWindowCount
