import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedArea
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedPairs
import Papers.WP.Proof.Spectral.Supercritical.RootLeafIsolation.Order

/-! The simultaneous Q.6 area and non-nesting event on the original WP surface. -/

noncomputable section
set_option autoImplicit false
universe u v w z
open scoped ENNReal _root_.Topology UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.PruningRetainedGoodEvent
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.Stage1.PruningRetainedArea WP.V5.Stage1.NestedPlanarOrbits
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.RootLeafIsolation

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H)

/-- Either an eligible nested pair occurs or the eligible cap area exceeds
the threshold used for central mass. -/
def retainedBudgetBadEvent (g n : ℕ) (tau delta : ℝ) : Set (G.Moduli g n (fun _ => 0)) :=
  retainedPairEvent T tau delta ∪ shortEligibleCapAreaEvent H g n tau delta

lemma retained_budget_bad_event_measurable (MI : MirzakhaniIntegration G H T)
    (g n : ℕ) (tau delta : ℝ) :
    MeasurableSet (retainedBudgetBadEvent T g n tau delta) :=
  (retained_pair_event_measurable T MI tau delta).union
    (shortEligibleCapAreaEvent_measurable H g n tau delta)

/-- Both sources of failure are simultaneously negligible for the paper's
same logarithmic cutoffs under the two original scale limits. -/
theorem retained_budget_bad_event_tendsto_zero_of_limits (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hη : Tendsto (fun g : ℕ => denseEta g (n g) * Real.log ((n g : ℝ) + 2) ^ 8)
      atTop (𝓝 0))
    (hg : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ 4 / (g : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun g : ℕ =>
      let L := Real.log ((n g : ℝ) + 2)
      wpProbability G g (n g) (retainedBudgetBadEvent T g (n g) (L ^ 2 / denseS P g (n g)) L⁻¹))
      atTop (𝓝 0) := by
  have hp := actual_dense_retained_pair_probability_tendsto_zero_of_limit T MI n hn hη
  have ha := short_eligible_cap_area_event_tendsto_zero_of_limit H T MI n hn hg
  have hu := hp.add ha
  rw [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _ => zero_le))
  exact Eventually.of_forall (fun g => measure_union_le _ _)

/-- Both sources of failure are simultaneously negligible for the paper's
same logarithmic cutoffs under (18.6). -/
theorem persistence_retained_budget_bad_event_tendsto_zero (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n) :
    Tendsto (fun g : ℕ =>
      let L := Real.log ((n g : ℝ) + 2)
      wpProbability G g (n g) (retainedBudgetBadEvent T g (n g) (L ^ 2 / denseS P g (n g)) L⁻¹))
      atTop (𝓝 0) :=
  retained_budget_bad_event_tendsto_zero_of_limits T MI n hn
    (persistence_dense_eta_log_eighth_tendsto_zero P n hn hw)
    (persistence_log_fourth_div_genus_tendsto_zero n hn hw)

section ActualCut

variable (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (kappa : Fin k → H.Primitive g n X) (ho : T.orbitMem o X kappa)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance retainedGoodDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance retainedGoodFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)
local notation "pieces" => CutComponentRealization.piece (Cuts.cut o X kappa ho)

/-- Both inequalities apply to the same actual physical retained edges.
Sides can contain many original pieces before contraction. -/
theorem actual_retained_sides_incomparable_and_area_le_half (C : CollarGeometry G H T)
    (hg : 17 ≤ g) (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin k → Finset (Fin (T.cut o).components)) (b tau delta : ℝ) (hb : 0 ≤ b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hbπ : b ≤ Real.pi / 3) (hδ : delta ≤ b / 4)
    (hcollar : delta < 2 * Real.arsinh 1) (hlen : ∀ e, H.length (kappa e) ≤ delta)
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (kappa e) = some ((T.cut o).cuspSet (U e)))
    (hbad : X ∉ retainedBudgetBadEvent T g n tau delta) :
    let K := actualTrimmedAmbient l.group F b
    let E := retainedSourceEdges A T AC o X kappa l p U K b tau
    (∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f) ∧
    (∑ e ∈ E, nativeSideMass A T AC o X kappa l p (U e) univ) ≤
      (OrbitSurface.area l.group K).toReal / 2 := by
  let K := actualTrimmedAmbient l.group F b
  let E := retainedSourceEdges A T AC o X kappa l p U K b tau
  change (∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f) ∧ _
  refine ⟨?_, actual_retained_full_area_le_half_trimmed_of_not_mem T A AC Cuts o X kappa ho l
    (by omega) p hp hY U b tau delta hb hsmall hbπ hδ hlen hside hgen hlabel
    (fun h => hbad (Or.inr h))⟩
  intro e he f hf hsub
  have hcusp := strict_cusp_subset_of_planar_side_subset (T.cut o) (T.cut_stable o)
    e f (U e) (U f) (hside e) (hgen e) (hside f) (hgen f) hsub
  have hel (r : Fin k) (hr : r ∈ E) :
      H.length (kappa r) ≤ physicalP * tau * ((((T.cut o).cuspSet (U r)).card : ℝ) - 1) := by
    have ht := (retained_source_edge_eligible A T AC Cuts o X kappa ho l
      p hp hY U K b tau delta hδ r hr (hlen r) (hside r) (hgen r) _ (hlabel r) rfl).2
    rwa [planarPrimitiveCuspType_of_side H (kappa r) _ (hlabel r)] at ht
  exact hbad (Or.inl (actual_eligible_nested_pair_mem_retained_event T C hg X (kappa f) (kappa e)
    _ _ (hlabel f) (hlabel e) hcusp tau delta hcollar (hlen f) (hlen e) (hel f hf) (hel e he)))

end ActualCut
end WP.V5.Stage1.PruningRetainedGoodEvent
