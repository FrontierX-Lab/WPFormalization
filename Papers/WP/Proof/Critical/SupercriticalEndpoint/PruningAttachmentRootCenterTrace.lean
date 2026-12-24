import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNestedRootCenter
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentLeafTrace
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedRootMass
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRootCenteringDisjoint

/-! The physical root-centering pair weights in (Q.7) on the original cut. -/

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
open WP.V5.Stage1.NestedPlanarOrbits WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.PruningRootCenteringDisjoint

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
local instance rootCenterDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance rootCenterFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "pieces" => CutComponentRealization.piece (Cuts.cut o X κ ho)

/-- The trimmed high-side mass and the two conductances give the pointwise
comparison with the normalized cusp and length weight on the original WP surface. -/
theorem actual_root_center_trace_pair_le
    (hn : 1 ≤ n) (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin k → Finset (Fin (T.cut o).components)) (b τ δ : ℝ) (hδ : δ ≤ b / 4)
    (hlen : ∀ e, H.length (κ e) ≤ δ)
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hRootMass : Real.pi * (n : ℝ) / 2 ≤ nativeRetainedRootMass A T AC o X κ l p U b τ)
    (f e : Fin k) :
    let K := actualTrimmedAmbient l.group F b
    let M₀ := nativeRetainedRootMass A T AC o X κ l p U b τ
    let W := fun e => nativeSideMass A T AC o X κ l p (U e) K
    let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
    ENNReal.ofReal ((c f / c e) * (W e / M₀) ^ 2) ≤ 32 * ENNReal.ofReal
      ((((((T.cut o).cuspSet (U e)).card : ℝ) - 1) / (n : ℝ)) ^ 2 *
        (H.length (κ f) / H.length (κ e))) := by
  dsimp only
  let K := actualTrimmedAmbient l.group F b
  let M₀ := nativeRetainedRootMass A T AC o X κ l p U b τ
  let W := fun e => nativeSideMass A T AC o X κ l p (U e) K
  let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
  let d := (((T.cut o).cuspSet (U e)).card : ℝ) - 1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpN : 0 < Real.pi * (n : ℝ) / 2 := by positivity
  have hW : 0 ≤ W e := nativeSideMass_nonneg A T AC o X κ l p (U e) K
  have hUpper : W e ≤ 2 * Real.pi * d :=
    nativeSideMass_le A T AC Cuts o X κ ho l p hp hY e (U e) (hside e) (hgen e) K
  have hMassRatio : W e / M₀ ≤ 4 * (d / (n : ℝ)) := by
    calc
      _ ≤ W e / (Real.pi * (n : ℝ) / 2) :=
        div_le_div_of_nonneg_left hW hpN hRootMass
      _ ≤ (2 * Real.pi * d) / (Real.pi * (n : ℝ) / 2) :=
        div_le_div_of_nonneg_right hUpper hpN.le
      _ = _ := by
        field_simp [Real.pi_ne_zero, hn'.ne']
        ring
  have hCond : c f / c e ≤ 2 * (H.length (κ f) / H.length (κ e)) :=
    physical_conductance_ratio_le _ _ δ b
      (H.length_pos _) (H.length_pos _) (hlen f) (hlen e) hδ
  have hMassSq := pow_le_pow_left₀ (div_nonneg hW (hpN.trans_le hRootMass).le) hMassRatio 2
  change ENNReal.ofReal ((c f / c e) * (W e / M₀) ^ 2) ≤
    32 * ENNReal.ofReal ((d / (n : ℝ)) ^ 2 * (H.length (κ f) / H.length (κ e)))
  rw [show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2 * (H.length (κ f) / H.length (κ e))) * (4 * (d / (n : ℝ))) ^ 2 :=
      mul_le_mul hCond hMassSq (sq_nonneg _)
        (mul_nonneg (by norm_num) (div_nonneg (H.length_pos _).le (H.length_pos _).le))
    _ = _ := by ring

set_option maxHeartbeats 2200000 in
-- The declaration uses the common realized cut and both ordered path fibers.
/-- The distinct retained/high pairs of either nested order give the
actual root-centering trace contribution, controlled by the corresponding WP statistic. -/
theorem actual_retained_nested_root_center_trace_le_statistic (C : CollarGeometry G H T)
    (hg : 17 ≤ g) (hn : 1 ≤ n) (p : Fin (T.cut o).components → ℍ)
    (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin k → Finset (Fin (T.cut o).components)) (b τ δ : ℝ)
    (hδ : δ ≤ b / 4) (hcollar : δ < 2 * Real.arsinh 1) (hlen : ∀ e, H.length (κ e) ≤ δ)
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (κ e) = some ((T.cut o).cuspSet (U e)))
    (hRootMass : Real.pi * (n : ℝ) / 2 ≤ nativeRetainedRootMass A T AC o X κ l p U b τ)
    (outerHigh : Bool) :
    let K := actualTrimmedAmbient l.group F b
    let E := retainedSourceEdges A T AC o X κ l p U K b τ
    let M₀ := nativeRetainedRootMass A T AC o X κ l p U b τ
    let W := fun e => nativeSideMass A T AC o X κ l p (U e) K
    let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
    let pairs := (E ×ˢ (Finset.univ \ E)).filter
      (fun q => if outerHigh then U q.1 ⊂ U q.2 else U q.2 ⊂ U q.1)
    (∑ q ∈ pairs, ENNReal.ofReal ((c q.1 / c q.2) * (W q.2 / M₀) ^ 2)) ≤
      32 * allNestedRootCenterStatistic T outerHigh τ δ X := by
  classical
  dsimp only
  let K := actualTrimmedAmbient l.group F b
  let E := retainedSourceEdges A T AC o X κ l p U K b τ
  let M₀ := nativeRetainedRootMass A T AC o X κ l p U b τ
  let W := fun e => nativeSideMass A T AC o X κ l p (U e) K
  let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
  let pairs := (E ×ˢ (Finset.univ \ E)).filter
    (fun q => if outerHigh then U q.1 ⊂ U q.2 else U q.2 ⊂ U q.1)
  let d (e : Fin k) : ℝ := (((T.cut o).cuspSet (U e)).card : ℝ) - 1
  let γ (q : Fin k × Fin k) := if outerHigh then (κ q.2, κ q.1) else (κ q.1, κ q.2)
  let S (γ : H.Primitive g n X) := (H.planarSide γ).getD ∅
  have hS (e : Fin k) : S (κ e) = (T.cut o).cuspSet (U e) := by simp [S, hlabel e]
  have hInjective : Function.Injective γ := by
    intro e f hef
    have hκ := T.orbit_injective o X κ ho
    cases outerHigh
    · change (κ e.1, κ e.2) = (κ f.1, κ f.2) at hef
      exact Prod.ext (hκ (congrArg Prod.fst hef)) (hκ (congrArg Prod.snd hef))
    · change (κ e.2, κ e.1) = (κ f.2, κ f.1) at hef
      exact Prod.ext (hκ (congrArg Prod.snd hef)) (hκ (congrArg Prod.fst hef))
  have hStat := nested_root_center_weight_sum_le_statistic T C hg X outerHigh τ δ hcollar
    (pairs.image γ) (fun q => S q.1) (fun q => S q.2) (by
      intro q hq
      obtain ⟨ef, hef, rfl⟩ := Finset.mem_image.mp hq
      have hProduct := Finset.mem_filter.mp hef
      have hRet := (Finset.mem_product.mp hProduct.1).1
      have hEligible := (retained_source_edge_eligible A T AC Cuts o X κ ho l
        p hp hY U K b τ δ hδ ef.1 hRet (hlen ef.1) (hside ef.1) (hgen ef.1)
        _ (hlabel ef.1) rfl).2
      rw [planarPrimitiveCuspType_of_side H (κ ef.1) _ (hlabel ef.1)] at hEligible
      cases outerHigh
      · have hNest : U ef.2 ⊂ U ef.1 := hProduct.2
        simp only [γ, hS, Bool.false_eq_true, ite_false]
        exact ⟨hlabel ef.1, hlabel ef.2,
          strict_cusp_subset_of_planar_side_subset (T.cut o) (T.cut_stable o)
            ef.2 ef.1 (U ef.2) (U ef.1) (hside ef.2) (hgen ef.2)
            (hside ef.1) (hgen ef.1) hNest,
          hlen ef.1, hlen ef.2, hEligible⟩
      · have hNest : U ef.1 ⊂ U ef.2 := hProduct.2
        simp only [γ, hS, ite_true]
        exact ⟨hlabel ef.2, hlabel ef.1,
          strict_cusp_subset_of_planar_side_subset (T.cut o) (T.cut_stable o)
            ef.1 ef.2 (U ef.1) (U ef.2) (hside ef.1) (hgen ef.1)
            (hside ef.2) (hgen ef.2) hNest,
          hlen ef.2, hlen ef.1, hEligible⟩)
  rw [Finset.sum_image (fun _ _ _ _ h => hInjective h)] at hStat
  have hWeight :
      (∑ q ∈ pairs, ENNReal.ofReal
        ((d q.2 / (n : ℝ)) ^ 2 * (H.length (κ q.1) / H.length (κ q.2)))) ≤
          allNestedRootCenterStatistic T outerHigh τ δ X := by
    cases outerHigh <;> simpa [γ, hS, d] using hStat
  change (∑ q ∈ pairs, ENNReal.ofReal ((c q.1 / c q.2) * (W q.2 / M₀) ^ 2)) ≤ _
  calc
    _ ≤ ∑ q ∈ pairs, 32 * ENNReal.ofReal
        ((d q.2 / (n : ℝ)) ^ 2 * (H.length (κ q.1) / H.length (κ q.2))) := by
      apply Finset.sum_le_sum
      intro q _
      exact actual_root_center_trace_pair_le T A AC Cuts o X κ ho l hn
        p hp hY U b τ δ hδ hlen hside hgen hRootMass q.1 q.2
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul' le_rfl hWeight

set_option maxHeartbeats 2200000 in
-- The physical retained/high indices and the WP high/retained order are interchanged here.
/-- The disjoint retained/high pairs in the actual root-centering trace
are bounded by the original WP two-cap statistic. -/
theorem actual_retained_disjoint_root_center_trace_le_statistic (C : CollarGeometry G H T)
    (hg : 1 ≤ g) (hn : 1 ≤ n) (p : Fin (T.cut o).components → ℍ)
    (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin k → Finset (Fin (T.cut o).components)) (b τ δ : ℝ)
    (hδ : δ ≤ b / 4) (hcollar : δ < 2 * Real.arsinh 1) (hlen : ∀ e, H.length (κ e) ≤ δ)
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (κ e) = some ((T.cut o).cuspSet (U e)))
    (hRootMass : Real.pi * (n : ℝ) / 2 ≤ nativeRetainedRootMass A T AC o X κ l p U b τ) :
    let K := actualTrimmedAmbient l.group F b
    let E := retainedSourceEdges A T AC o X κ l p U K b τ
    let M₀ := nativeRetainedRootMass A T AC o X κ l p U b τ
    let W := fun e => nativeSideMass A T AC o X κ l p (U e) K
    let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
    let pairs := (E ×ˢ (Finset.univ \ E)).filter (fun q => Disjoint (U q.1) (U q.2))
    (∑ q ∈ pairs, ENNReal.ofReal ((c q.1 / c q.2) * (W q.2 / M₀) ^ 2)) ≤
      32 * disjointRootCenteringStatistic T τ δ X := by
  classical
  dsimp only
  let K := actualTrimmedAmbient l.group F b
  let E := retainedSourceEdges A T AC o X κ l p U K b τ
  let M₀ := nativeRetainedRootMass A T AC o X κ l p U b τ
  let W := fun e => nativeSideMass A T AC o X κ l p (U e) K
  let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
  let pairs := (E ×ˢ (Finset.univ \ E)).filter (fun q => Disjoint (U q.1) (U q.2))
  let d (e : Fin k) : ℝ := (((T.cut o).cuspSet (U e)).card : ℝ) - 1
  let γ (q : Fin k × Fin k) := (κ q.2, κ q.1)
  have hInjective : Function.Injective γ := by
    intro e f hef
    have hκ := T.orbit_injective o X κ ho
    exact Prod.ext (hκ (congrArg Prod.snd hef)) (hκ (congrArg Prod.fst hef))
  have hType (e : Fin k) :
      planarPrimitiveCuspType H (κ e) = ((T.cut o).cuspSet (U e)).card :=
    planarPrimitiveCuspType_of_side H (κ e) _ (hlabel e)
  have hStat := disjoint_root_centering_weight_sum_le_statistic T C hg X τ δ hcollar
    (pairs.image γ) (by
      intro q hq
      obtain ⟨ef, hef, rfl⟩ := Finset.mem_image.mp hq
      have hProduct := Finset.mem_filter.mp hef
      have hRet := (Finset.mem_product.mp hProduct.1).1
      have hEligible := (retained_source_edge_eligible A T AC Cuts o X κ ho l
        p hp hY U K b τ δ hδ ef.1 hRet (hlen ef.1) (hside ef.1) (hgen ef.1)
        _ (hlabel ef.1) rfl).2
      rw [hType] at hEligible
      have hCuspDisjoint :
          Disjoint ((T.cut o).cuspSet (U ef.2)) ((T.cut o).cuspSet (U ef.1)) := by
        apply Finset.disjoint_left.mpr
        intro i he hf
        simp only [MulticurveCutData.cuspSet, Finset.mem_filter, Finset.mem_univ, true_and]
          at he hf
        exact Finset.disjoint_left.mp hProduct.2 hf he
      exact ⟨_, _, hlabel ef.2, hlabel ef.1, hCuspDisjoint, hlen ef.2, hlen ef.1, hEligible⟩)
  rw [Finset.sum_image (fun _ _ _ _ h => hInjective h)] at hStat
  have hWeight :
      (∑ q ∈ pairs, ENNReal.ofReal
        ((d q.2 / (n : ℝ)) ^ 2 * (H.length (κ q.1) / H.length (κ q.2)))) ≤
          disjointRootCenteringStatistic T τ δ X := by
    simpa only [γ, hType, d, div_pow] using hStat
  change (∑ q ∈ pairs, ENNReal.ofReal ((c q.1 / c q.2) * (W q.2 / M₀) ^ 2)) ≤ _
  calc
    _ ≤ ∑ q ∈ pairs, 32 * ENNReal.ofReal
        ((d q.2 / (n : ℝ)) ^ 2 * (H.length (κ q.1) / H.length (κ q.2))) := by
      apply Finset.sum_le_sum
      intro q _
      exact actual_root_center_trace_pair_le T A AC Cuts o X κ ho l hn
        p hp hY U b τ δ hδ hlen hside hgen hRootMass q.1 q.2
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul' le_rfl hWeight

end WP.V5.Stage1.PruningAttachment
