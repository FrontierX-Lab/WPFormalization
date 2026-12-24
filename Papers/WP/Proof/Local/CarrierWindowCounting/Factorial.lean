import Papers.WP.Proof.Local.CarrierWindowCounting.Covariance

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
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

/-- An actual legal-root cardinal is the constant indicator on ALL genuine
star roots. This does not assume large-genus uniqueness or choose a root. -/
theorem eligible_root_star_count {n r : ℕ} (D : MulticurveCutData n r) (M : ℕ) :
    (∑'c : {c : Fin D.components // ∀e : Fin r,∃b : Fin 2,D.edgeVertex (e,b)=c},
      if c.val ∈ eligibleRoots D M then (1 : ℝ≥0∞) else 0) =
        ((eligibleRoots D M).card : ℝ≥0∞) := by
  classical
  have ht0 := tsum_subtype {c : Fin D.components | ∀e : Fin r,∃b : Fin 2,D.edgeVertex (e,b)=c}
    (fun c => if c∈eligibleRoots D M then (1 : ℝ≥0∞) else 0)
  refine ht0.trans ?_
  rw [tsum_fintype]
  simp only [Set.indicator_apply,Set.mem_ofPred_eq]
  have ht (c : Fin D.components) :
      (if (∀e : Fin r,∃b : Fin 2,D.edgeVertex (e,b)=c) then
        (if c∈eligibleRoots D M then (1 : ℝ≥0∞) else 0) else 0) =
        if c∈eligibleRoots D M then 1 else 0 := by
    by_cases he : c∈eligibleRoots D M
    · have hh := (mem_eligibleRoots D M c).mp he
      simp [hh.2,he]
    · simp only [he,ite_false,ite_self]
  simp_rw [ht]
  have hfilter : (Finset.univ.filter (fun c : Fin D.components => c∈eligibleRoots D M)) =
      eligibleRoots D M := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact (Finset.sum_boole (fun c : Fin D.components => c∈eligibleRoots D M) Finset.univ).trans
    (congrArg (fun s : Finset (Fin D.components) => (s.card : ℝ≥0∞)) hfilter)

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance factorialDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance factorialFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n r : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) {W : ℝ}

/-- CONSTANT counting observable on Higher's SAME actual rooted Window
bijection, followed by the exact r! original edge-labelling multiplicity. -/
theorem actual_eligible_window_root_count_factorial (M : ℕ) :
    (∑'s : Window B r W, ((eligibleRoots (descriptor B hc l beta s) M).card : ℝ≥0∞)) =
      (r.factorial : ℝ≥0∞) * ∑'q : StarRecord B hc l beta,
        if q.catalogue.card=r ∧ q.catalogue⊆B.curves.short W ∧
          q.root∈eligibleRoots (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta) M
        then 1 else 0 := by
  calc
    _ = ∑'a : OrderedRoot B hc l beta r W,
        if a.2.val∈eligibleRoots (descriptor B hc l beta a.1) M then (1 : ℝ≥0∞) else 0 := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro s
      exact (eligible_root_star_count (descriptor B hc l beta s) M).symm
    _ = ∑'a : OrderedRoot B hc l beta r W,
        if (toUnlabelled B hc l beta a).1.root∈eligibleRoots
          (recordDescriptor B hc l (toUnlabelled B hc l beta a).1.catalogue
            (toUnlabelled B hc l beta a).1.simple
            (toUnlabelled B hc l beta a).1.disjoint beta) M then 1 else 0 := by
      apply tsum_congr
      intro a
      simp only [eligible_to_unlabelled B hc l beta M a]
    _ = ∑'a : UnlabelledWindow B hc l beta r W,
        if a.1.root∈eligibleRoots (recordDescriptor B hc l a.1.catalogue a.1.simple a.1.disjoint beta) M
        then 1 else 0 := (actualRootedWindowEquiv B hc l beta (r:=r) (W:=W)).tsum_eq
          (fun a : UnlabelledWindow B hc l beta r W =>
            if a.1.root∈eligibleRoots (recordDescriptor B hc l a.1.catalogue a.1.simple a.1.disjoint beta) M
            then (1 : ℝ≥0∞) else 0)
    _ = ∑'q : StarRecord B hc l beta, ∑'_s : {s : Window B r W // windowCatalogue B s=q.catalogue},
        if q.root∈eligibleRoots (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta) M
        then 1 else 0 := ENNReal.tsum_sigma' _
    _ = _ := by
      rw [←ENNReal.tsum_mul_left]
      apply tsum_congr
      intro q
      rw [actual_record_window_weight]
      by_cases he : q.catalogue.card=r ∧ q.catalogue⊆B.curves.short W
      · by_cases hq : q.root∈eligibleRoots
          (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta) M
        · simp [he.1,he.2,hq]
        · simp [hq]
      · simp only [he,ite_false]
        have hn : ¬(q.catalogue.card=r ∧ q.catalogue⊆B.curves.short W ∧
            q.root∈eligibleRoots (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta) M) :=
          fun h => he ⟨h.1,h.2.1⟩
        simp only [hn,ite_false,mul_zero]

end WP.V5.Stage1.CarrierWindowCount
