import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedJointEvent
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningWindowErrors

/-! The conditional original WP spectral comparison on a common Q.5 and Q.6 event. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators _root_.Topology

namespace WP.V5.Stage1.PruningWPComparison

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.LeafNeighborhood
open WP.V5.EndpointCuts WP.V5.EndpointWaists WP.Spectral.RelativeGeodesic
open WP.V5.Stage1.PruningRetainedGoodEvent WP.V5.Stage1.PruningRetainedArea
open WP.V5.Stage1.NestedPlanarOrbits
open WP.V5.Stage1.PruningRetainedStarComparison WP.V5.Stage1.PruningRetainedStarLower
open WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.PruningAttachment WP.V5.Spectral.SupercriticalStar
open WP.V5.Task2.CriticalMoving

set_option maxHeartbeats 3000000 in
-- The original gap, retained geometry and spectral comparison all use the same cut.
/-- The Q.5 good cut itself satisfies the Q.6 retained and central-mass
bounds outside the union of the two original WP exceptional events. The
actual whole-window comparison is on this very same cut. -/
theorem pruning_retained_star_comparison_high_probability_from_m1_of_retained_budget_limit
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ 8 /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0))
    (hbudget : Tendsto (fun g : ℕ =>
      let L := Real.log ((n g : ℝ) + 2)
      wpProbability G g (n g) (retainedBudgetBadEvent T g (n g) (L ^ 2 / denseS P g (n g)) L⁻¹))
      atTop (𝓝 0))
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) (W : ℝ) (hW : 0 ≤ W) :
    let L (g : ℕ) := Real.log ((n g : ℝ) + 2)
    let K (g : ℕ) := qWaistCutoff g (n g) C₁
    let δ (g : ℕ) := qPruningLength (n g)
    let b (g : ℕ) := (Real.sqrt (L g))⁻¹
    let τ (g : ℕ) := L g ^ 2 / denseS P g (n g)
    let γ (g : ℕ) := (c ^ 2 / (144 * C₁ ^ 2)) * (denseEpsilon g (n g) ^ 2 / L g ^ 4)
    ∃ B : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (B g)) ∧
      Tendsto (fun g => wpProbability G g (n g) (B g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, γ g ∈ Ioc 0 1 ∧ ∀ X ∉ B g,
        ∃ (r : ℕ) (f : Fin r → H.Primitive g (n g) X)
          (o : T.Orbit g (n g) r) (ho : T.orbitMem o X f)
          (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components)),
          let R := Cuts.cut o X f ho
          (∀ ξ, ξ ∈ pruningWaists X (δ g) ↔ ξ ∈ range f) ∧
          (WP.RandomGeometry.PlanarCut.graph (T.cut o)).IsTree ∧
          (R.piece root).model.genus = g ∧
          (∀ v (p : (WP.RandomGeometry.PlanarCut.graph (T.cut o)).Walk root v),
            p.IsPath → (p.length : ℝ) ≤ C₀ * L g) ∧
          (∀ e, (T.cut o).IsSide e (side e) ∧ (T.cut o).SideGenus (side e) 0 ∧ root ∉ side e ∧
            H.planarSide (f e) = some ((T.cut o).cuspSet (side e))) ∧
          (∀ e, (∑ j ∈ side e, (R.piece j).model.surface.area univ) ≤
            ENNReal.ofReal (2 * Real.pi * K g)) ∧
          ∀ l : SL2Lift (sourceDeck (A.model g (n g) X).surface),
            let M := A.model g (n g) X
            let hcomplete := AC.complete_domain g (n g) X
            letI : DiscreteTopology l.group := source_lift_discrete M.surface l
            letI : IsCancelSMul l.group ℍ := source_lift_free M.surface l
            let F := cutClasses M.surface hcomplete M.curves l (physicalCut A X f)
            let U := actualTrimmedAmbient l.group F (b g)
            ∃ (p : Fin (T.cut o).components → ℍ) (hp : ∀ j, p j ∈ cutOpen l.group F),
              (∀ j, sourceImage M hcomplete l F (p j) =
                (R.piece j).point '' intrinsicInterior (R.piece j).model) ∧
              (∀ j, originalNeumannVarianceGap (pieceGroup l.group F (p j))
                (pieceDomain l.group F (p j))
                (pieceDomain_interior_nonempty l.group F (p j) (hp j)) (γ g)) ∧
              let E := retainedSourceEdges A T AC o X f l p side U (b g) (τ g)
              let m₀ := nativeRetainedRootMass A T AC o X f l p side (b g) (τ g)
              let m := nativeRetainedLeafMass A T AC o X f l p side (b g) (τ g)
              let κ := nativeRetainedConductance A T AC o X f l p side (b g) (τ g)
              let Lobs := originalAttachmentGramNorm (T.cut o) side E
                (componentIndex (T.cut o) side E)
                (fun v => (nativeMaskedMeasure A T AC o X f l p (b g) v).real univ)
                (fun e => conductance (H.length (f e))
                  (physicalTrimmingRadius (H.length (f e)) (b g)))
              (∀ e ∈ E, ∀ f ∈ E, ¬ side e ⊂ side f) ∧
              (∑ e ∈ E, nativeSideMass A T AC o X f l p (side e) univ) ≤
                (OrbitSurface.area l.group U).toReal / 2 ∧
              (OrbitSurface.area l.group U).toReal / 2 ≤ m₀ ∧
              Real.pi * (n g : ℝ) / 2 ≤ m₀ ∧
              0 < m₀ ∧
              ∀ (hG : PartialSpectral.GraphSingleValued
                  (ActualOperator.closedDifferentialGraph l.group)),
                ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)) →
                ∀ Λ ∈ Icc 0 (W / denseS P g (n g)),
                  let aΛ := pruningComparisonMass Λ (b g) (γ g) (C₀ * L g) (τ g) (K g)
                  let BΛ := pruningComparisonEnergy (δ g) (b g) (γ g) (τ g) (K g) Lobs
                  (starPositiveCount m₀ m κ Λ : ℝ≥0∞) ≤
                    ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ∧
                  ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ≤
                    (starPositiveCount m₀ m κ (BΛ * Λ / aΛ) : ℝ≥0∞) := by
  classical
  dsimp only
  let L (g : ℕ) := Real.log ((n g : ℝ) + 2)
  let b (g : ℕ) := (Real.sqrt (L g))⁻¹
  let τ (g : ℕ) := L g ^ 2 / denseS P g (n g)
  let B (g : ℕ) := retainedBudgetBadEvent T g (n g) (τ g) (qPruningLength (n g))
  obtain ⟨E, hE, hlimE, hgapEvent⟩ := pruning_neumann_gaps_from_finiteCut_m1
    A T AC Cuts C MI RG hm1 id n tendsto_id hn C₀ C₁ c hC₀ hC₁ hc hcδ
  have hlimB : Tendsto (fun g => wpProbability G g (n g) (B g)) atTop (𝓝 0) :=
    hbudget
  have hlim := hlimE.add hlimB
  rw [add_zero] at hlim
  refine ⟨fun g => E g ∪ B g,
    fun g => (hE g).union (retained_budget_bad_event_measurable T MI g (n g) _ _), ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall (fun _ => zero_le)
    · exact Eventually.of_forall (fun _ => measure_union_le _ _)
  obtain ⟨_, _, _, _, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  have hC₁₀ : 0 < C₁ := lt_of_lt_of_le (by norm_num) hC₁
  have ha : 0 < c ^ 2 / (144 * C₁ ^ 2) := by positivity
  have hwin := window_mass_uniform_of_log_eighth P n hn hw _ C₀ C₁ W ha hC₀.le hC₁₀.le hW
    (show 0 < (1 : ℝ) / 2 by norm_num)
  have hquarter := window_subquarter_of_log_eighth P n hn hw W hW
  filter_upwards [hgapEvent, eventually_pruning_trim_bounds n hn, eventually_ge_atTop 17, hscale,
    hwin, hquarter] with g hLayout htrim hg hSc hWin hQuarter
  refine ⟨hLayout.1, ?_⟩
  intro X hX
  have hbad : X ∉ B g := fun h => hX (Or.inr h)
  obtain ⟨r, f, o, ho, root, side, hfamily, htree, hroot, hdepth, hside, harea, hNative⟩ :=
    hLayout.2 X (fun h => hX (Or.inl h))
  have hg1 : 1 ≤ g := by omega
  have hlen (e : Fin r) : H.length (f e) ≤ qPruningLength (n g) :=
    (mem_pruningWaists.mp ((hfamily _).mpr (mem_range_self _))).1
  have hlabel (e : Fin r) : H.planarSide (f e) = some ((T.cut o).cuspSet (side e)) :=
    (T.planarSide_iff o X f ho hg1 e _).mpr ⟨side e, (hside e).1, (hside e).2.1, rfl⟩
  refine ⟨r, f, o, ho, root, side, hfamily, htree, hroot, hdepth, ?_, harea, ?_⟩
  · intro e
    exact ⟨(hside e).1, (hside e).2.1, (hside e).2.2, hlabel e⟩
  intro l
  let M := A.model g (n g) X
  let _ : DiscreteTopology l.group := source_lift_discrete M.surface l
  let _ : IsCancelSMul l.group ℍ := source_lift_free M.surface l
  obtain ⟨p, hp, himage, hgap⟩ := hNative l
  obtain ⟨hb, hsmall, hbπ, hδ, hcollar⟩ := htrim
  have hS e := (hside e).1
  have hgen e := (hside e).2.1
  obtain ⟨hnest, hmass⟩ := actual_retained_sides_incomparable_and_area_le_half T A AC Cuts
    o X f ho l C hg p hp himage side (b g) (τ g) _ hb hsmall hbπ hδ hcollar hlen
    hS hgen hlabel hbad
  have hrootMass := native_retained_root_mass_ge_half_of_not_mem A T AC Cuts
    o X f ho l hg1 p hp himage side (b g) (τ g) _ hb hsmall hbπ hδ hlen hS hgen hlabel hbad
  have hTotal := source_native_trimmed_area_genus_lower A T AC o X f ho l
    (show 2 ≤ g by omega) _ _ hb hsmall hbπ hlen hδ
  have hProd : 0 < Real.pi * (g : ℝ) :=
    mul_pos Real.pi_pos (by exact_mod_cast (show 0 < g by omega))
  have hcentral : 0 < nativeRetainedRootMass A T AC o X f l p side (b g) (τ g) :=
    (half_pos (hProd.trans_le hTotal)).trans_le hrootMass
  have hcusps := actual_trimmed_area_cusp_lower T A AC o X f ho l hg1
    _ _ hb hsmall hbπ hδ hlen
  have hrootCuspMass := (div_le_div_of_nonneg_right hcusps (by norm_num)).trans hrootMass
  refine ⟨p, hp, himage, hgap, hnest, hmass, hrootMass, hrootCuspMass, hcentral, ?_⟩
  intro hG hnoncompact Λ hΛ
  have hL : 0 < L g := Real.log_pos
    (show 1 < (n g : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) (n g)])
  have hbg : 0 < b g := inv_pos.mpr (Real.sqrt_pos.mpr hL)
  have hδ₀ : 0 ≤ qPruningLength (n g) := (inv_pos.mpr hL).le
  have hτ : 0 < τ g := div_pos (sq_pos_of_pos hL) hSc.2.2.1
  have hK : 0 ≤ qWaistCutoff g (n g) C₁ := by
    exact div_nonneg (mul_nonneg hC₁₀.le hL.le) hSc.1.le
  have hMass := (abs_lt.mp (hWin Λ hΛ)).1
  let γg := (c ^ 2 / (144 * C₁ ^ 2)) * (denseEpsilon g (n g) ^ 2 / L g ^ 4)
  have hγ₀ : 0 < γg := hLayout.1.1
  have hγ₁ : γg ≤ 1 := hLayout.1.2
  have hΛmass : 0 < pruningComparisonMass Λ (b g) γg (C₀ * L g) (τ g)
      (qWaistCutoff g (n g) C₁) := by
    change -(1 / 2 : ℝ) < pruningComparisonMass Λ (b g) γg (C₀ * L g) (τ g)
      (qWaistCutoff g (n g) C₁) - 1 at hMass
    linarith only [hMass]
  exact retained_star_count_sandwich A T AC Cuts o X f ho l p hp side (b g) (τ g)
    himage root hS (fun e => (hside e).2.2) hnest hcentral
    (qPruningLength (n g)) γg
    (C₀ * L g) (qWaistCutoff g (n g) C₁) hbg hδ₀ hγ₀ hγ₁ hdepth
    hτ hK hsmall hδ hlen harea hgap hG hnoncompact Λ hΛ.1 (hΛ.2.trans_lt hQuarter) hΛmass

set_option maxHeartbeats 3000000 in
-- The original gap, retained geometry and spectral comparison all use the same cut.
/-- The Q.5 good cut itself satisfies the Q.6 retained and central-mass
bounds outside the union of the two original WP exceptional events. The
actual whole-window comparison is on this very same cut. -/
theorem pruning_retained_star_comparison_high_probability_from_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) (W : ℝ) (hW : 0 ≤ W) : type_of% (
      pruning_retained_star_comparison_high_probability_from_m1_of_retained_budget_limit A T AC Cuts C MI RG hm1 n hn
        (persistence_log_eighth_div_scale_tendsto_zero P n hn hw)
        (persistence_retained_budget_bad_event_tendsto_zero T MI n hn hw)
        C₀ C₁ c hC₀ hC₁ hc hcδ W hW
  ) :=
  pruning_retained_star_comparison_high_probability_from_m1_of_retained_budget_limit A T AC Cuts C MI RG hm1 n hn
    (persistence_log_eighth_div_scale_tendsto_zero P n hn hw)
    (persistence_retained_budget_bad_event_tendsto_zero T MI n hn hw)
    C₀ C₁ c hC₀ hC₁ hc hcδ W hW

end WP.V5.Stage1.PruningWPComparison
