import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentRootCenterTrace
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentTrace

/-! The entire root-centering pair sum in (Q.7) on the original cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w z

open Set MeasureTheory
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.PruningAttachment

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.NestedPlanarOrbits WP.V5.Stage1.PruningRootCenteringDisjoint

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (ho : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance rootCenterTotalDiscrete : DiscreteTopology l.group :=
  source_lift_discrete (B).surface l
local instance rootCenterTotalFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "pieces" => CutComponentRealization.piece (Cuts.cut o X κ ho)

set_option maxHeartbeats 2400000 in
-- All three weighted pair statistics use the same native trimmed cut.
/-- Every original retained/high pair falls in one of the two nested orders
or the disjoint case. Their WP observables control the whole physical
root-centering contribution with a single normalization. -/
theorem actual_retained_root_center_trace_le_statistics (C : CollarGeometry G H T)
    (hg : 17 ≤ g) (hn : 1 ≤ n) (p : Fin (T.cut o).components → ℍ)
    (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin k → Finset (Fin (T.cut o).components)) (b τ δ : ℝ)
    (hδ : δ ≤ b / 4) (hcollar : δ < 2 * Real.arsinh 1) (hlen : ∀ e, H.length (κ e) ≤ δ)
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (κ e) = some ((T.cut o).cuspSet (U e)))
    (hRootMass : Real.pi * (n : ℝ) / 2 ≤ nativeRetainedRootMass A T AC o X κ l p U b τ)
    (root : Fin (T.cut o).components) (hroot : ∀ e, root ∉ U e) :
    let K := actualTrimmedAmbient l.group F b
    let E := retainedSourceEdges A T AC o X κ l p U K b τ
    let M₀ := nativeRetainedRootMass A T AC o X κ l p U b τ
    let W := fun e => nativeSideMass A T AC o X κ l p (U e) K
    let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
    (∑ q ∈ E ×ˢ (Finset.univ \ E), ENNReal.ofReal ((c q.1 / c q.2) * (W q.2 / M₀) ^ 2)) ≤
      32 * (allNestedRootCenterStatistic T true τ δ X + allNestedRootCenterStatistic T false τ δ X +
        disjointRootCenteringStatistic T τ δ X) := by
  classical
  dsimp only
  let K := actualTrimmedAmbient l.group F b
  let E := retainedSourceEdges A T AC o X κ l p U K b τ
  let M₀ := nativeRetainedRootMass A T AC o X κ l p U b τ
  let W := fun e => nativeSideMass A T AC o X κ l p (U e) K
  let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
  let pairs := E ×ˢ (Finset.univ \ E)
  let w (q : Fin k × Fin k) := ENNReal.ofReal ((c q.1 / c q.2) * (W q.2 / M₀) ^ 2)
  let highOuter (q : Fin k × Fin k) := U q.1 ⊂ U q.2
  let highInner (q : Fin k × Fin k) := U q.2 ⊂ U q.1
  let disjoint (q : Fin k × Fin k) := Disjoint (U q.1) (U q.2)
  have ho' := actual_retained_nested_root_center_trace_le_statistic T A AC Cuts o X κ ho l C
    hg hn p hp hY U b τ δ hδ hcollar hlen hside hgen hlabel hRootMass true
  have hi' := actual_retained_nested_root_center_trace_le_statistic T A AC Cuts o X κ ho l C
    hg hn p hp hY U b τ δ hδ hcollar hlen hside hgen hlabel hRootMass false
  have hd' := actual_retained_disjoint_root_center_trace_le_statistic T A AC Cuts o X κ ho l C
    (by omega) hn p hp hY U b τ δ hδ hcollar hlen hside hgen hlabel hRootMass
  dsimp only at ho' hi' hd'
  simp only [ite_true] at ho'
  simp only [Bool.false_eq_true, ite_false] at hi'
  change (∑ q ∈ pairs.filter highOuter, w q) ≤ _ at ho'
  change (∑ q ∈ pairs.filter highInner, w q) ≤ _ at hi'
  change (∑ q ∈ pairs.filter disjoint, w q) ≤ _ at hd'
  change (∑ q ∈ pairs, w q) ≤ _
  calc
    _ ≤ ∑ q ∈ pairs,
        ((if highOuter q then w q else 0) + (if highInner q then w q else 0) +
          (if disjoint q then w q else 0)) := by
      apply Finset.sum_le_sum
      intro q hq
      have h := Finset.mem_product.mp hq
      have hne : q.1 ≠ q.2 := fun e => (Finset.mem_sdiff.mp h.2).2 (e ▸ h.1)
      rcases rooted_sides_strict_trichotomy (T.cut o) U hside root hroot hne with h₁ | h₂ | h₃
      · rw [ite_eq_left (show highOuter q from h₁)]
        exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
      · rw [ite_eq_left (show highInner q from h₂)]
        exact (le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)
      · rw [ite_eq_left (show disjoint q from h₃)]
        exact le_add_of_nonneg_left zero_le
    _ = (∑ q ∈ pairs.filter highOuter, w q) + (∑ q ∈ pairs.filter highInner, w q) +
        (∑ q ∈ pairs.filter disjoint, w q) := by
      simp only [Finset.sum_filter, Finset.sum_add_distrib]
    _ ≤ _ := by
      rw [mul_add, mul_add]
      exact add_le_add (add_le_add ho' hi') hd'

end WP.V5.Stage1.PruningAttachment
