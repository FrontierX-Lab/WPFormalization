import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedGoodEvent
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRoot

/-! Count every actual retained nested pair in the measurable statistic of (Q.6). -/

noncomputable section

set_option autoImplicit false

universe u v w z

open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.Stage1.NestedPlanarOrbits

open WP.Critical WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.Stage1.NestedPlanar
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H)

set_option maxHeartbeats 600000 in
-- Unfold the several finite sums of types and the dependent orbit fibers.
/-- Each distinct eligible ordered pair contributes one to the same original
WP statistic. The representative orbit and realization may vary by pair. -/
theorem eligible_nested_pairs_card_le_statistic {g n : ℕ}
    (C : CollarGeometry G H T) (hg : 17 ≤ g)
    (X : G.Moduli g n (fun _ => 0)) (τ δ : ℝ) (hδ : δ < 2 * Real.arsinh 1)
    (s : Finset (H.Primitive g n X × H.Primitive g n X))
    (hEligible : ∀ q ∈ s, ∃ S₀ S₁ : Finset (Fin n),
      H.planarSide q.1 = some S₀ ∧ H.planarSide q.2 = some S₁ ∧ S₁ ⊂ S₀ ∧
      H.length q.1 ≤ δ ∧ H.length q.2 ≤ δ ∧
      H.length q.1 ≤ physicalP * τ * ((S₀.card : ℝ) - 1) ∧
      H.length q.2 ≤ physicalP * τ * ((S₁.card : ℝ) - 1)) :
    (s.card : ℝ≥0∞) ≤ allRetainedPairStatistic T τ δ X := by
  classical
  let classes (j k : Fin n) :=
    rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (g := g) (n := n)
      (cuspNumbers n (j.val + 1) (k.val + 2))
  let Ω := Σ j : Fin n, Σ k : Fin n, Σ p : ↥(classes j k),
    {γ : Fin 2 → H.Primitive g n X // T.orbitMem p.val.val X γ}
  let weight (w : Ω) : ℝ≥0∞ :=
    if w.1.val + 1 + (w.2.1.val + 2) ≤ n then
      pantsWindowTest (retainedPairWindows τ δ (w.1.val + 1) (w.2.1.val + 2))
        (fun i => H.length (w.2.2.2.val i))
    else 0
  have hWitness (q : ↥s) :
      ∃ w : Ω, w.2.2.2.val = (![q.val.1, q.val.2] : Fin 2 → H.Primitive g n X) ∧
        weight w = 1 := by
    obtain ⟨S₀, S₁, hs₀, hs₁, hSub, hL₀, hL₁, hτ₀, hτ₁⟩ := hEligible q.val q.property
    obtain ⟨a, b, p, ha, hb, hab, hp, ho, hw⟩ :=
      actual_eligible_nested_pair_window_witness T C hg X _ _ S₀ S₁
        hs₀ hs₁ hSub τ δ hδ hL₀ hL₁ hτ₀ hτ₁
    let j : Fin n := ⟨a - 1, by omega⟩
    let k : Fin n := ⟨b - 2, by omega⟩
    have hj : j.val + 1 = a := by dsimp [j]; omega
    have hk : k.val + 2 = b := by dsimp [k]; omega
    have hp' : p ∈ classes j k := by simpa only [classes, hj, hk] using hp
    refine ⟨⟨j, k, ⟨p, hp'⟩, ⟨![q.val.1, q.val.2], ho⟩⟩, rfl, ?_⟩
    dsimp only [weight]
    rw [hj, hk, ite_eq_left hab]
    exact ite_eq_left hw
  choose f hf hUnit using hWitness
  have hInjective : Function.Injective f := by
    intro p q hpq
    have h := (hf p).symm.trans
      ((congrArg (fun w : Ω => w.2.2.2.val) hpq).trans (hf q))
    exact Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1))
  have hSum : ∑' w : Ω, weight w = allRetainedPairStatistic T τ δ X := by
    unfold Ω allRetainedPairStatistic
    rw [ENNReal.tsum_sigma', tsum_fintype]
    apply Finset.sum_congr rfl
    intro j _
    rw [ENNReal.tsum_sigma', tsum_fintype]
    apply Finset.sum_congr rfl
    intro k _
    rw [ENNReal.tsum_sigma', tsum_fintype]
    by_cases hv : j.val + 1 + (k.val + 2) ≤ n
    · simp only [weight, ite_eq_left hv]
      let integrand
          (p : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) (g := g) (n := n)) :=
        T.orbitSum p.val (pantsWindowTest (retainedPairWindows τ δ (j.val + 1) (k.val + 2))) X
      change (∑ p : ↥(classes j k), integrand p.val) = ∑ p ∈ classes j k, integrand p
      exact Finset.sum_coe_sort (classes j k) integrand
    · simp [weight, hv]
  calc
    (s.card : ℝ≥0∞) = ∑' _q : ↥s, (1 : ℝ≥0∞) := by simp [tsum_fintype]
    _ = ∑' q : ↥s, weight (f q) := by simp only [hUnit]
    _ ≤ ∑' w : Ω, weight w := ENNReal.tsum_comp_le_tsum_of_injective hInjective weight
    _ = _ := hSum

end WP.V5.Stage1.NestedPlanarOrbits

namespace WP.V5.Stage1.PruningRetainedGoodEvent

open WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.Stage1.NestedPlanarOrbits
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.RootLeafIsolation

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
local instance pairCountDiscrete : DiscreteTopology l.group :=
  source_lift_discrete (B).surface l
local instance pairCountFree : IsCancelSMul l.group ℍ :=
  source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "pieces" => CutComponentRealization.piece (Cuts.cut o X κ ho)

/-- Dominate the number of pairs of actual retained nested edges by the
measurable pair statistic on their original WP surface, including surfaces
with several distinct nested pairs. -/
theorem actual_retained_nested_pairs_card_le_statistic (C : CollarGeometry G H T)
    (hg : 17 ≤ g) (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin k → Finset (Fin (T.cut o).components)) (b τ δ : ℝ)
    (hδ : δ ≤ b / 4) (hcollar : δ < 2 * Real.arsinh 1)
    (hlen : ∀ e, H.length (κ e) ≤ δ)
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (κ e) = some ((T.cut o).cuspSet (U e))) :
    let E := retainedSourceEdges A T AC o X κ l p U (actualTrimmedAmbient l.group F b) b τ
    (((E ×ˢ E).filter (fun ef => U ef.2 ⊂ U ef.1)).card : ℝ≥0∞) ≤
      allRetainedPairStatistic T τ δ X := by
  classical
  let K := actualTrimmedAmbient l.group F b
  let E := retainedSourceEdges A T AC o X κ l p U K b τ
  let N := (E ×ˢ E).filter (fun ef => U ef.2 ⊂ U ef.1)
  let pair (ef : Fin k × Fin k) := (κ ef.1, κ ef.2)
  have hInj : Function.Injective pair := by
    intro e f he
    have hκ := T.orbit_injective o X κ ho
    exact Prod.ext (hκ (congrArg Prod.fst he)) (hκ (congrArg Prod.snd he))
  change (N.card : ℝ≥0∞) ≤ _
  rw [← Finset.card_image_of_injective N hInj]
  apply eligible_nested_pairs_card_le_statistic T C hg X τ δ hcollar
  intro q hq
  obtain ⟨ef, hef, rfl⟩ := Finset.mem_image.mp hq
  have hProduct := Finset.mem_filter.mp hef
  obtain ⟨he, hf⟩ := Finset.mem_product.mp hProduct.1
  have hSub := hProduct.2
  have hEligible (e : Fin k) (he : e ∈ E) :
      H.length (κ e) ≤ physicalP * τ * ((((T.cut o).cuspSet (U e)).card : ℝ) - 1) := by
    have hy := (retained_source_edge_eligible A T AC Cuts o X κ ho l
      p hp hY U K b τ δ hδ e he (hlen e) (hside e) (hgen e) _ (hlabel e) rfl).2
    rwa [planarPrimitiveCuspType_of_side H (κ e) _ (hlabel e)] at hy
  exact ⟨(T.cut o).cuspSet (U ef.1), (T.cut o).cuspSet (U ef.2), hlabel ef.1, hlabel ef.2,
    strict_cusp_subset_of_planar_side_subset (T.cut o) (T.cut_stable o)
      ef.2 ef.1 (U ef.2) (U ef.1) (hside ef.2) (hgen ef.2) (hside ef.1) (hgen ef.1) hSub,
    hlen ef.1, hlen ef.2, hEligible ef.1 he, hEligible ef.2 hf⟩

end WP.V5.Stage1.PruningRetainedGoodEvent

namespace WP.V5.EndpointCuts

open WP.External

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}

/-- The exact size of the original complete pruning family is a finite sum
of the original measurable planar counts. It can guard the orbit sums for
statistics on complete pruning tuples. -/
theorem pruningWaists_card_eq_planarCount_sum {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (δ : ℝ) :
    (pruningWaists (H := H) X δ).card =
      ∑ j ∈ Finset.range (n - 1), H.planarCount X (j + 2) δ := by
  classical
  let F (j : ℕ) := H.shortPlanar X (j + 2) δ
  have hAll : pruningWaists (H := H) X δ = (Finset.range (n - 1)).biUnion F := by
    ext γ
    rw [mem_pruningWaists, Finset.mem_biUnion]
    constructor
    · rintro ⟨hL, S, hS⟩
      have hlo := H.planar_stable γ S hS
      have hhi : S.card ≤ n := by simpa using Finset.card_le_univ S
      exact ⟨S.card - 2, Finset.mem_range.mpr (by omega),
        (H.mem_shortPlanar _ _ _ _).mpr ⟨hL, S, hS, by omega⟩⟩
    · rintro ⟨j, _, hγ⟩
      obtain ⟨hL, S, hS, _⟩ := (H.mem_shortPlanar X (j + 2) δ γ).mp hγ
      exact ⟨hL, S, hS⟩
  rw [hAll, Finset.card_biUnion]
  · simp only [F, H.planarCount_eq_card]
  · intro j _ k _ hjk
    apply Finset.disjoint_left.mpr
    intro γ hj hk
    have h := (H.planarLabels_card γ (j + 2) δ hj).symm.trans
      (H.planarLabels_card γ (k + 2) δ hk)
    exact hjk (by omega)

theorem measurable_pruningWaists_card {g n : ℕ} (δ : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => (pruningWaists (H := H) X δ).card) := by
  simp_rw [pruningWaists_card_eq_planarCount_sum]
  exact Finset.measurable_sum _ (fun j _ => H.measurable_planarCount g n (j + 2) δ)

end WP.V5.EndpointCuts
