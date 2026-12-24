import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentLeafTrace

/-! The root-ancestor part of the physical trace in (Q.7). -/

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
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.RootLeafIsolation WP.RandomGeometry
open WP.V5.Stage1.NestedPlanarOrbits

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
local instance ancestorDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance ancestorFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "pieces" => CutComponentRealization.piece (Cuts.cut o X κ ho)

/-- For each physical retained edge, the original high ancestors charge
exactly the ordered high/retained pair orientation of the WP statistic. -/
theorem actual_retained_ancestor_trace_le_statistic (C : CollarGeometry G H T)
    (hg : 17 ≤ g) (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin k → Finset (Fin (T.cut o).components)) (b τ δ : ℝ)
    (hδ : δ ≤ b / 4) (hcollar : δ < 2 * Real.arsinh 1)
    (hlen : ∀ e, H.length (κ e) ≤ δ)
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (κ e) = some ((T.cut o).cuspSet (U e))) :
    let K := actualTrimmedAmbient l.group F b
    let E := retainedSourceEdges A T AC o X κ l p U K b τ
    let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
    let pairs := (E ×ˢ (Finset.univ \ E)).filter (fun q => U q.1 ⊂ U q.2)
    (∑ q ∈ pairs, ENNReal.ofReal (c q.1 / c q.2)) ≤
      2 * allHighRetainedAncestorStatistic T τ δ X := by
  classical
  dsimp only
  let K := actualTrimmedAmbient l.group F b
  let E := retainedSourceEdges A T AC o X κ l p U K b τ
  let pairs := (E ×ˢ (Finset.univ \ E)).filter (fun q => U q.1 ⊂ U q.2)
  let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
  let γ (q : Fin k × Fin k) := (κ q.2, κ q.1)
  have hInj : Function.Injective γ := by
    intro e f hef
    have hκ := T.orbit_injective o X κ ho
    exact Prod.ext (hκ (congrArg Prod.snd hef)) (hκ (congrArg Prod.fst hef))
  have hStat := high_retained_ancestor_weight_sum_le_statistic T C hg X τ δ hcollar
    (pairs.image γ) (by
      intro q hq
      obtain ⟨ef, hef, rfl⟩ := Finset.mem_image.mp hq
      have ht := Finset.mem_filter.mp hef
      have hRet := (Finset.mem_product.mp ht.1).1
      have hEligible := (retained_source_edge_eligible A T AC Cuts o X κ ho l p hp hY
        U K b τ δ hδ ef.1 hRet (hlen ef.1) (hside ef.1) (hgen ef.1)
        _ (hlabel ef.1) rfl).2
      rw [planarPrimitiveCuspType_of_side H (κ ef.1) _ (hlabel ef.1)] at hEligible
      exact ⟨_, _, hlabel ef.2, hlabel ef.1,
        strict_cusp_subset_of_planar_side_subset (T.cut o) (T.cut_stable o)
          ef.1 ef.2 (U ef.1) (U ef.2) (hside ef.1) (hgen ef.1)
          (hside ef.2) (hgen ef.2) ht.2,
        hlen ef.2, hlen ef.1, hEligible⟩)
  rw [Finset.sum_image (fun _ _ _ _ h => hInj h)] at hStat
  change (∑ q ∈ pairs, ENNReal.ofReal (c q.1 / c q.2)) ≤ _
  calc
    _ ≤ ∑ q ∈ pairs, 2 * ENNReal.ofReal (H.length (κ q.1) / H.length (κ q.2)) := by
      apply Finset.sum_le_sum
      intro q _
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (physical_conductance_ratio_le _ _ δ b
        (H.length_pos _) (H.length_pos _) (hlen q.1) (hlen q.2) hδ)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul' le_rfl hStat

end WP.V5.Stage1.PruningAttachment
