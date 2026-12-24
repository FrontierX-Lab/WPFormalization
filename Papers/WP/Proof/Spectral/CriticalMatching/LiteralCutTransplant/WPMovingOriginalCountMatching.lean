import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeWitnessGrowingBox
import Papers.WP.Proof.Spectral.Scalar.EdgeRadiusNumerical
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.K17SameSurfaceSupports
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalGoodPantsMeasurable
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingSourceMatching

/-! The first discarded moment of the literal good catalogue gives the
physical event of (K.18) as well as the model tail used in (K.19). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.RandomGeometry WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral.HeckeScalarProof WP.V5.Critical.DisjointPants
open scoped UpperHalfPlane BigOperators ENNReal _root_.Topology Classical

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,uT} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B) (n : ℕ → ℕ)

section Radius

variable (radius : ℕ → ℝ)

private def originalMovingGoodThresholdBinAtRadius {g : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g (n g))
    (X : G.Moduli g (n g) (fun _ => 0)) (a₀ a : ℝ) : Finset (H.Primitive g (n g) X) :=
  originalMovingGoodBin AC Cuts hg X (edgeWaistCutoff a₀ (cuspScale g (n g))) (sourceLift W g (n g) hs X)
    (radius g) (Icc 0 (edgeWaistCutoff a (cuspScale g (n g))))

/-- Good pants above a closed model threshold, selected with the same
competitor cutoff a₀ and radius as all other thresholds in the argument. -/
def originalMovingGoodThresholdCountAtRadius (a₀ a : ℝ) (g : ℕ)
    (X : G.Moduli g (n g) (fun _ => 0)) : ℕ :=
  if hg : 1 ≤ g then
    if hs : WP.Stable g (n g) then
      (originalMovingGoodThresholdBinAtRadius AC Cuts W n radius hg hs X a₀ a).card
    else 0
  else 0

private theorem good_threshold_count_eq_at_radius {g : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g (n g))
    (X : G.Moduli g (n g) (fun _ => 0)) (a₀ a : ℝ) :
    originalMovingGoodThresholdCountAtRadius AC Cuts W n radius a₀ a g X =
      (originalMovingGoodThresholdBinAtRadius AC Cuts W n radius hg hs X a₀ a).card := by
  simp only [originalMovingGoodThresholdCountAtRadius, dite_eq_left hg, dite_eq_left hs]

private theorem measurable_good_threshold_count_at_radius {g : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g (n g))
    (a₀ a : ℝ) : Measurable (originalMovingGoodThresholdCountAtRadius AC Cuts W n radius a₀ a g) := by
  rw [show originalMovingGoodThresholdCountAtRadius AC Cuts W n radius a₀ a g =
    fun X => (originalMovingGoodThresholdBinAtRadius AC Cuts W n radius hg hs X a₀ a).card from
      funext (fun X => good_threshold_count_eq_at_radius AC Cuts W n radius hg hs X a₀ a)]
  exact measurable_originalMovingGoodBin_card AC Cuts hs hg B (sourceLift W g (n g) hs)
    _ _ _ measurableSet_Icc

private theorem original_good_threshold_subset_at_radius {g : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g (n g))
    (X : G.Moduli g (n g) (fun _ => 0)) (a₀ a : ℝ) :
    originalMovingGoodThresholdBinAtRadius AC Cuts W n radius hg hs X a₀ a ⊆
      H.shortPlanar X 2 (edgeWaistCutoff a (cuspScale g (n g))) := by
  intro γ hγ
  have h := (mem_originalMovingGoodBin AC Cuts hg X _ _ _ _ γ).mp hγ
  exact (H.mem_shortPlanar X 2 _ γ).mpr
    ⟨h.1.2, ((H.mem_shortPlanar X 2 _ γ).mp h.2.choose).2⟩

private theorem moving_model_count_eq_card {g : ℕ}
    (X : G.Moduli g (n g) (fun _ => 0)) (a : ℝ) (ha : 0 < a) (hc : 0 < cuspScale g (n g))
    (hSmall : a*(cuspScale g (n g))^2 < 1/4) :
    pantsEnergyCount H X (1/4 - a*(cuspScale g (n g))^2) =
      (H.shortPlanar X 2 (edgeWaistCutoff a (cuspScale g (n g)))).card := by
  rw [pantsEnergyCount_eq_prefix H X _ _ (moving_edge_model_energy_iff_cutoff a _ ha hc hSmall)]
  exact H.planarCount_eq_card X 2 _

/-- The discarded list for a stricter deficit threshold is a subset of
the discarded list at the original threshold, using one good catalogue. -/
theorem original_moving_good_threshold_loss_le_at_radius {g : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g (n g))
    (X : G.Moduli g (n g) (fun _ => 0)) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < cuspScale g (n g)) (hSmall : b*(cuspScale g (n g))^2 < 1/4) :
    pantsEnergyCount H X (1/4 - b*(cuspScale g (n g))^2) -
        originalMovingGoodThresholdCountAtRadius AC Cuts W n radius a b g X ≤
      pantsEnergyCount H X (1/4 - a*(cuspScale g (n g))^2) -
        originalMovingGoodThresholdCountAtRadius AC Cuts W n radius a a g X := by
  let c := cuspScale g (n g)
  let Full (d : ℝ) := H.shortPlanar X 2 (edgeWaistCutoff d c)
  let Good (d : ℝ) := originalMovingGoodThresholdBinAtRadius AC Cuts W n radius hg hs X a d
  have hOrder : a*c^2 ≤ b*c^2 := mul_le_mul_of_nonneg_right hab (sq_nonneg c)
  have hSmall₀ : a*c^2 < 1/4 := hOrder.trans_lt hSmall
  have hb : 0 < b := ha.trans_le hab
  have hCutB := (actual_waist_threshold_exact b c hb hc hSmall).1.le
  have hCut : edgeWaistCutoff b c ≤ edgeWaistCutoff a c := by
    apply (moving_edge_model_energy_iff_cutoff a c ha hc hSmall₀ _ hCutB).mp
    exact ((moving_edge_model_energy_iff_cutoff b c hb hc hSmall _ hCutB).mpr le_rfl).trans
      (sub_le_sub_left hOrder _)
  have hSub : Full b \ Good b ⊆ Full a \ Good a := by
    intro γ hγ
    obtain ⟨hγ,hBad⟩ := Finset.mem_sdiff.mp hγ
    obtain ⟨hLength,hType⟩ := (H.mem_shortPlanar X 2 _ γ).mp hγ
    apply Finset.mem_sdiff.mpr
    refine ⟨(H.mem_shortPlanar X 2 _ γ).mpr ⟨hLength.trans hCut,hType⟩,?_⟩
    intro hGood
    apply hBad
    have h := (mem_originalMovingGoodBin AC Cuts hg X _ _ _ _ γ).mp hGood
    exact (mem_originalMovingGoodBin AC Cuts hg X _ _ _ _ γ).mpr
      ⟨⟨(H.length_pos γ).le,hLength⟩,h.2⟩
  rw [moving_model_count_eq_card n X b hb hc hSmall, moving_model_count_eq_card n X a ha hc hSmall₀,
    good_threshold_count_eq_at_radius AC Cuts W n radius hg hs, good_threshold_count_eq_at_radius AC Cuts W n radius hg hs]
  change (Full b).card - (Good b).card ≤ (Full a).card - (Good a).card
  rw [← Finset.card_sdiff_of_subset (original_good_threshold_subset_at_radius AC Cuts W n radius hg hs X a b),
    ← Finset.card_sdiff_of_subset (original_good_threshold_subset_at_radius AC Cuts W n radius hg hs X a a)]
  exact Finset.card_le_card hSub

private theorem original_good_threshold_enumeration_at_radius {g : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g (n g))
    (X : G.Moduli g (n g) (fun _ => 0)) (a₀ a : ℝ) (_hc : 0 < cuspScale g (n g))
    (hRadius : 0 ≤ radius g) :
    ∃ γ : Fin (originalMovingGoodThresholdCountAtRadius AC Cuts W n radius a₀ a g X) → H.Primitive g (n g) X,
      Function.Injective γ ∧
      (∀ i, H.length (γ i) ≤ edgeWaistCutoff a (cuspScale g (n g))) ∧
      (∀ i, ∃ hm : γ i ∈ H.shortPlanar X 2 (edgeWaistCutoff a₀ (cuspScale g (n g))),
        originalMovingPantsGood AC Cuts hg X (edgeWaistCutoff a₀ (cuspScale g (n g)))
          (sourceLift W g (n g) hs X) (radius g) ⟨γ i,hm⟩) ∧
      (∀ i j, i ≠ j → T.disjoint (γ i) (γ j)) := by
  rw [good_threshold_count_eq_at_radius AC Cuts W n radius hg hs]
  let C := originalMovingGoodThresholdBinAtRadius AC Cuts W n radius hg hs X a₀ a
  let γ (i : Fin C.card) := (C.equivFin.symm i).val
  have hγ (i : Fin C.card) := (C.equivFin.symm i).property
  have hMem (i : Fin C.card) := (mem_originalMovingGoodBin AC Cuts hg X _ _ _ _ (γ i)).mp (hγ i)
  have hInj : Function.Injective γ :=
    fun _ _ h => C.equivFin.symm.injective (Subtype.ext h)
  refine ⟨γ,hInj,fun i => (hMem i).1.2,fun i => (hMem i).2,?_⟩
  intro i j hij
  obtain ⟨hi,hGi⟩ := (hMem i).2
  obtain ⟨hj,_⟩ := (hMem j).2
  exact originalMovingPantsGood_disjoint AC Cuts hg X _ _ _ hRadius ⟨γ i,hi⟩ ⟨γ j,hj⟩
    hGi (hInj.ne hij)

private theorem original_good_threshold_trial_cut_at_radius {g : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g (n g))
    (X : G.Moduli g (n g) (fun _ => 0)) (a₀ a : ℝ) (ha : 0 < a) (hc : 0 < cuspScale g (n g))
    (hSmall : a*(cuspScale g (n g))^2 < 1/4) (hRadius : 0 ≤ radius g) (k : ℕ)
    (hCard : originalMovingGoodThresholdCountAtRadius AC Cuts W n radius a₀ a g X = k) :
    ∃ (o : T.Orbit g (n g) k) (κ : Fin k → H.Primitive g (n g) X),
      ∃ hκ : T.orbitMem o X κ, ∃ leaf : Fin k → Fin (T.cut o).components,
      (∀ i, PantsLeafData (T.cut o) i (leaf i)) ∧
      (∀ i, modelEnergy (H.length (κ i)) ≤ 1/4 - a*(cuspScale g (n g))^2) ∧
      let B₀ := A.model g (n g) X
      let hc₀ := AC.complete_domain g (n g) X
      let l := sourceLift W g (n g) hs X
      let F := cutClasses B₀.surface hc₀ B₀.curves l (physicalCut A X κ)
      ∀ z : Fin k → ℍ, (∀ i, z i ∈ cutOpen l.group F) →
      (∀ i, sourceImage B₀ hc₀ l F (z i) =
        ((Cuts.cut o X κ hκ).piece (leaf i)).point ''
          intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) →
      Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z
        (fun _ => radius g)) := by
  subst k
  obtain ⟨γ,hγ,hLength,hGood,hDis⟩ := original_good_threshold_enumeration_at_radius AC Cuts W n radius hg hs X a₀ a hc hRadius
  choose hMem hGood using hGood
  have hType (i : _) := ((H.mem_shortPlanar X 2 _ (γ i)).mp (hMem i)).2
  choose U hU hN using hType
  obtain ⟨o,ho,_⟩ := T.orbit_partition X γ hγ (fun i => H.planar_simple _ _ (hU i)) hDis
  have hLeaf (i : _) := planar_two_cusp_leaf_labels (T.cut o) (T.cut_stable o)
    i (U i) ((T.planarSide_iff o X γ ho hg i (U i)).mp (hU i)) (hN i)
  choose leaf hLeaf _hLabels using hLeaf
  refine ⟨o,γ,ho,leaf,hLeaf,fun i =>
    (moving_edge_model_energy_iff_cutoff a (cuspScale g (n g)) ha hc hSmall _ (H.length_pos _).le).mpr (hLength i),?_⟩
  dsimp only
  intro z hz hImage
  obtain ⟨hEmbed,hSep⟩ := originalMovingGood_isolation_of_actual_cut AC Cuts hg X _
    (sourceLift W g (n g) hs X) (radius g) o γ ho leaf hLeaf hMem hGood
  exact joint_original_neighborhood_of_physical_isolation T AC Cuts o X γ ho
    (sourceLift W g (n g) hs X) leaf hLeaf z (radius g) hz hImage hEmbed hSep

/-- The original good catalogue covers the whole stricter prefix off a
vanishing WP event once the first closed-tail discard vanishes. The event
carries the same ordered physical cut and joint embedding as (K.18). -/
theorem wp_moving_original_good_event_of_discard_at_radius
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (a η : ℝ) (ha : 0 < a) (hη : 0 < η)
    (hRadius : ∀ᶠ g in atTop, 0 ≤ radius g)
    (hDiscard : Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        ((pantsEnergyCount H X (1/4 - a*(cuspScale g (n g))^2) -
          originalMovingGoodThresholdCountAtRadius AC Cuts W n radius a a g X : ℕ) : ℝ≥0∞)
        ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
      Tendsto (fun g => wpProbability G g (n g) (E g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop,
        let c := cuspScale g (n g)
        ∀ (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _ => 0)), X ∉ E g →
        let k := pantsEnergyCount H X (1/4-(a+η)*c^2)
        ∃ (o : T.Orbit g (n g) k) (κ : Fin k → H.Primitive g (n g) X),
          ∃ hκ : T.orbitMem o X κ, ∃ leaf : Fin k → Fin (T.cut o).components,
          (∀ i, PantsLeafData (T.cut o) i (leaf i)) ∧
          (∀ i, modelEnergy (H.length (κ i)) ≤ 1/4-(a+η)*c^2) ∧
          let B₀ := A.model g (n g) X
          let hc₀ := AC.complete_domain g (n g) X
          let l := sourceLift W g (n g) hs X
          let F := cutClasses B₀.surface hc₀ B₀.curves l (physicalCut A X κ)
          ∀ (z : Fin k → ℍ), (∀ i,z i ∈ cutOpen l.group F) →
          (∀ i, sourceImage B₀ hc₀ l F (z i) =
            ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) →
          Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => radius g)) := by
  let b := a+η
  let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :=
    pantsEnergyCount H X (1/4 - b*(cuspScale g (n g))^2)
  let Good := originalMovingGoodThresholdCountAtRadius AC Cuts W n radius a b
  let E (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) := {X | Good g X < Z g X}
  obtain ⟨hPos,_⟩ := original_moving_log_waist_regime n hc hclog
  have hb : 0 < b := add_pos ha hη
  have hSmall : ∀ᶠ g in atTop, b*(cuspScale g (n g))^2 < 1/4 := by
    have h := (hc.pow 2).const_mul b
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at h
    exact h.eventually (eventually_lt_nhds (by norm_num))
  refine ⟨E,?_,?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDiscard
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hPos,hSmall,eventually_ge_atTop (2 : ℕ)] with g hcPos hCut hg
    have hg₁ : 1 ≤ g := by omega
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    have hE : MeasurableSet (E g) :=
      measurableSet_lt (measurable_good_threshold_count_at_radius AC Cuts W n radius hg₁ hs a b)
        (pantsEnergyCount_measurable H _ (sub_pos.mpr hCut)
          (sub_lt_self _ (mul_pos hb (sq_pos_of_pos hcPos))))
    rw [← lintegral_indicator_one hE]
    apply lintegral_mono
    intro X
    by_cases hX : X ∈ E g
    · rw [Set.indicator_of_mem hX]
      have hOne : 1 ≤ Z g X - Good g X :=
        Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hX)
      have hLoss := original_moving_good_threshold_loss_le_at_radius AC Cuts W n radius hg₁ hs X a b ha
        (le_add_of_nonneg_right hη.le) hcPos hCut
      change (1 : ℝ≥0∞) ≤ ((pantsEnergyCount H X (1/4 - a*(cuspScale g (n g))^2) -
        originalMovingGoodThresholdCountAtRadius AC Cuts W n radius a a g X : ℕ) : ℝ≥0∞)
      exact_mod_cast hOne.trans hLoss
    · rw [Set.indicator_of_notMem hX]
      exact zero_le
  · filter_upwards [hPos,hSmall,eventually_ge_atTop (2 : ℕ),hRadius] with g hcPos hCut hg hR
    dsimp only
    intro hs X hX
    have hg₁ : 1 ≤ g := by omega
    have hLe : Good g X ≤ Z g X := by
      dsimp only [Good,Z]
      rw [good_threshold_count_eq_at_radius AC Cuts W n radius hg₁ hs, moving_model_count_eq_card n X b hb hcPos hCut]
      exact Finset.card_le_card (original_good_threshold_subset_at_radius AC Cuts W n radius hg₁ hs X a b)
    have hCard : Good g X = Z g X := le_antisymm hLe (le_of_not_gt hX)
    exact original_good_threshold_trial_cut_at_radius AC Cuts W n radius hg₁ hs X a b hb hcPos hCut hR _ hCard

end Radius

private def originalMovingGoodThresholdBin {g : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g (n g))
    (X : G.Moduli g (n g) (fun _ => 0)) (a₀ a : ℝ) : Finset (H.Primitive g (n g) X) :=
  originalMovingGoodBin AC Cuts hg X (edgeWaistCutoff a₀ (cuspScale g (n g))) (sourceLift W g (n g) hs X)
    (edgeGoodRadius g (cuspScale g (n g))) (Icc 0 (edgeWaistCutoff a (cuspScale g (n g))))

/-- Good pants above a closed model threshold, selected with the same
competitor cutoff a₀ and radius as all other thresholds in the argument. -/
def originalMovingGoodThresholdCount (a₀ a : ℝ) (g : ℕ)
    (X : G.Moduli g (n g) (fun _ => 0)) : ℕ :=
  if hg : 1 ≤ g then
    if hs : WP.Stable g (n g) then
      (originalMovingGoodThresholdBin AC Cuts W n hg hs X a₀ a).card
    else 0
  else 0

private theorem good_threshold_count_eq {g : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g (n g))
    (X : G.Moduli g (n g) (fun _ => 0)) (a₀ a : ℝ) :
    originalMovingGoodThresholdCount AC Cuts W n a₀ a g X =
      (originalMovingGoodThresholdBin AC Cuts W n hg hs X a₀ a).card := by
  simp only [originalMovingGoodThresholdCount, dite_eq_left hg, dite_eq_left hs]

private theorem measurable_good_threshold_count {g : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g (n g))
    (a₀ a : ℝ) : Measurable (originalMovingGoodThresholdCount AC Cuts W n a₀ a g) := by
  rw [show originalMovingGoodThresholdCount AC Cuts W n a₀ a g =
    fun X => (originalMovingGoodThresholdBin AC Cuts W n hg hs X a₀ a).card from
      funext (fun X => good_threshold_count_eq AC Cuts W n hg hs X a₀ a)]
  exact measurable_originalMovingGoodBin_card AC Cuts hs hg B (sourceLift W g (n g) hs)
    _ _ _ measurableSet_Icc

theorem original_moving_good_threshold_loss_le {g : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g (n g))
    (X : G.Moduli g (n g) (fun _ => 0)) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < cuspScale g (n g)) (hSmall : b*(cuspScale g (n g))^2 < 1/4) :
    pantsEnergyCount H X (1/4 - b*(cuspScale g (n g))^2) -
        originalMovingGoodThresholdCount AC Cuts W n a b g X ≤
      pantsEnergyCount H X (1/4 - a*(cuspScale g (n g))^2) -
        originalMovingGoodThresholdCount AC Cuts W n a a g X :=
  original_moving_good_threshold_loss_le_at_radius AC Cuts W n
    (fun j => edgeGoodRadius j (cuspScale j (n j))) hg hs X a b ha hab hc hSmall

theorem wp_moving_original_good_event_of_discard
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (a η : ℝ) (ha : 0 < a) (hη : 0 < η)
    (hDiscard : Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        ((pantsEnergyCount H X (1/4 - a*(cuspScale g (n g))^2) -
          originalMovingGoodThresholdCount AC Cuts W n a a g X : ℕ) : ℝ≥0∞)
        ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
      Tendsto (fun g => wpProbability G g (n g) (E g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop,
        let c := cuspScale g (n g)
        ∀ (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _ => 0)), X ∉ E g →
        let k := pantsEnergyCount H X (1/4-(a+η)*c^2)
        ∃ (o : T.Orbit g (n g) k) (κ : Fin k → H.Primitive g (n g) X),
          ∃ hκ : T.orbitMem o X κ, ∃ leaf : Fin k → Fin (T.cut o).components,
          (∀ i, PantsLeafData (T.cut o) i (leaf i)) ∧
          (∀ i, modelEnergy (H.length (κ i)) ≤ 1/4-(a+η)*c^2) ∧
          let B₀ := A.model g (n g) X
          let hc₀ := AC.complete_domain g (n g) X
          let l := sourceLift W g (n g) hs X
          let F := cutClasses B₀.surface hc₀ B₀.curves l (physicalCut A X κ)
          ∀ (z : Fin k → ℍ), (∀ i,z i ∈ cutOpen l.group F) →
          (∀ i, sourceImage B₀ hc₀ l F (z i) =
            ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) →
          Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => edgeGoodRadius g c)) := by
  apply wp_moving_original_good_event_of_discard_at_radius AC Cuts W n
    (fun j => edgeGoodRadius j (cuspScale j (n j))) hc hclog a η ha hη ?_ hDiscard
  filter_upwards [(original_moving_log_waist_regime n hc hclog).1] with g hg
  unfold edgeGoodRadius edgeRadius edgeTransition
  positivity

private theorem original_good_threshold_subset {g : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g (n g))
    (X : G.Moduli g (n g) (fun _ => 0)) (a₀ a : ℝ) :
    originalMovingGoodThresholdBin AC Cuts W n hg hs X a₀ a ⊆
      H.shortPlanar X 2 (edgeWaistCutoff a (cuspScale g (n g))) :=
  original_good_threshold_subset_at_radius AC Cuts W n
    (fun j => edgeGoodRadius j (cuspScale j (n j))) hg hs X a₀ a

private theorem original_good_threshold_enumeration {g : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g (n g))
    (X : G.Moduli g (n g) (fun _ => 0)) (a₀ a : ℝ) (hc : 0 < cuspScale g (n g)) :
    ∃ γ : Fin (originalMovingGoodThresholdCount AC Cuts W n a₀ a g X) → H.Primitive g (n g) X,
      Function.Injective γ ∧
      (∀ i, H.length (γ i) ≤ edgeWaistCutoff a (cuspScale g (n g))) ∧
      (∀ i, ∃ hm : γ i ∈ H.shortPlanar X 2 (edgeWaistCutoff a₀ (cuspScale g (n g))),
        originalMovingPantsGood AC Cuts hg X (edgeWaistCutoff a₀ (cuspScale g (n g)))
          (sourceLift W g (n g) hs X) (edgeGoodRadius g (cuspScale g (n g))) ⟨γ i,hm⟩) ∧
      (∀ i j, i ≠ j → T.disjoint (γ i) (γ j)) := by
  have hR : 0 ≤ edgeGoodRadius g (cuspScale g (n g)) := by
    unfold edgeGoodRadius edgeRadius edgeTransition
    positivity
  exact original_good_threshold_enumeration_at_radius AC Cuts W n
    (fun j => edgeGoodRadius j (cuspScale j (n j))) hg hs X a₀ a hc hR

/-- The (K.18) lower-count probability follows from the first-order (K.12)
discard at the original threshold, using the same catalogue at the buffer. -/
theorem wp_moving_count_probability_of_original_good_discard
    (MI : MirzakhaniIntegration G H T)
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop)
    (a η : ℝ) (ha : 0 < a) (hη : 0 < η)
    (hDiscard : Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        ((pantsEnergyCount H X (1/4 - a*(cuspScale g (n g))^2) -
          originalMovingGoodThresholdCount AC Cuts W n a a g X : ℕ) : ℝ≥0∞)
        ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    Tendsto (fun g => wpProbability G g (n g) {X |
      (pantsEnergyCount H X (1/4 - (a+η)*(cuspScale g (n g))^2) : ℝ≥0∞) ≤
        sourcePositiveCount W hG Q g (n g) (1/4 - a*(cuspScale g (n g))^2) X}) atTop (𝓝 1)  :=
  wp_moving_count_probability_of_original_good_event T AC Cuts MI D M N FF hs03 hG Q n
    hc hclog a η ha hη
    (wp_moving_original_good_event_of_discard AC Cuts W n hc hclog a η ha hη hDiscard)

/-- The original marked good catalogue gives uniform integrability of
the full closed model tail on the same WP source. -/
theorem wp_moving_original_model_tail_of_good_discard
    (MI : MirzakhaniIntegration G H T)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop)
    (a : ℝ) (ha : 0 < a)
    (hDiscard : Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        ((pantsEnergyCount H X (1/4 - a*(cuspScale g (n g))^2) -
          originalMovingGoodThresholdCount AC Cuts W n a a g X : ℕ) : ℝ≥0∞)
        ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ g in atTop,
      (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        let Z := pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2)
        if K < Z then (Z : ℝ≥0∞) else 0 ∂wpProbability G g (n g)) ≤ ENNReal.ofReal ε := by
  have hPos := (original_moving_log_waist_regime n hc hclog).1
  have hSmall : ∀ᶠ g in atTop, a*(cuspScale g (n g))^2 < 1/4 := by
    have h := (hc.pow 2).const_mul a
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at h
    exact h.eventually (eventually_lt_nhds (by norm_num))
  let Good := originalMovingGoodThresholdCount AC Cuts W n a a
  have hMeas : ∀ᶠ g in atTop, Measurable (Good g) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with g hg
    have hg₁ : 1 ≤ g := by omega
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact measurable_good_threshold_count AC Cuts W n hg₁ hs a a
  have hGood : ∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _ => 0),
      ∃ γ : Fin (Good g X) → H.Primitive g (n g) X,
        Function.Injective γ ∧
        (∀ i, modelEnergy (H.length (γ i)) ≤ 1/4 - a*(cuspScale g (n g))^2) ∧
        (∀ i, ∃ U : Finset (Fin (n g)), H.planarSide (γ i) = some U ∧ U.card = 2) ∧
        (∀ i j, i ≠ j → T.disjoint (γ i) (γ j)) := by
    filter_upwards [hPos,hSmall,eventually_ge_atTop (2 : ℕ)] with g hPc hC hg
    have hg₁ : 1 ≤ g := by omega
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    intro X
    obtain ⟨γ,hγ,hLength,hGood,hDis⟩ := original_good_threshold_enumeration AC Cuts W n hg₁ hs X a a hPc
    refine ⟨γ,hγ,fun i =>
      (moving_edge_model_energy_iff_cutoff a (cuspScale g (n g)) ha hPc hC _ (H.length_pos _).le).mpr (hLength i),
      fun i => ((H.mem_shortPlanar X 2 _ (γ i)).mp (hGood i).choose).2, hDis⟩
  exact wp_moving_model_tail_of_expected_discard T MI n hc hclog a ha
    Good hMeas hGood hDiscard

/-- The exact (K.19) count comparison, conditional only on the first
discarded moment (K.12) of the original good catalogue at closed thresholds. -/
theorem wp_moving_count_L1_of_original_good_discard
    {A : HuangCarrierGeometry G H} (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop)
    (a : ℝ) (ha : 0 < a)
    (hDiscard : Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        ((pantsEnergyCount H X (1/4 - a*(cuspScale g (n g))^2) -
          originalMovingGoodThresholdCount AC Cuts W n a a g X : ℕ) : ℝ≥0∞)
        ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |(sourcePositiveCount W hG Q g (n g) (1/4 - a*(cuspScale g (n g))^2) X).toReal -
        (pantsEnergyCount H X (1/4 - a*(cuspScale g (n g))^2) : ℝ)| ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hMean := (actual_source_moving_count_mean G H A B W D hG Q S R b FS BG J PC n
    hc hPos hLog a ha).2
  have hTails := wp_moving_original_model_tail_of_good_discard AC Cuts W n MI hc hclog a ha hDiscard
  apply wp_moving_count_L1_of_moving_means_and_lower T MI hG Q n hc hclog a ha hTails _ hMean
  intro η hη
  exact wp_moving_count_probability_of_original_good_discard AC Cuts W n MI D.slices A.bordered D.native
    FF hs03 hG Q hc hclog a η ha hη hDiscard


/-- The first-order loss (K.12) follows by counting the same short physical
augmented cut for each rejected candidate. The root complexity need only
fit in the genus budget, which allows an unbounded complexity cap. -/
theorem wp_moving_original_good_first_discard_of_coarse_witness
    (MI : MirzakhaniIntegration G H T)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (a : ℝ) (ha : 0 < a)
    (hWitness : ∀ᶠ g in atTop,
      let c := cuspScale g (n g)
      let S := edgeWaistCutoff a c
      let R := edgeGoodRadius g c
      ∀ (hg : 1 ≤ g) (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _ => 0))
        (γ : {γ : H.Primitive g (n g) X // γ ∈ H.shortPlanar X 2 S}),
        ¬ originalMovingPantsGood AC Cuts hg X S (sourceLift W g (n g) hs X) R γ →
        ∃ (ν : Fin 3) (ι : Fin 1 ↪ Fin (1+ν.val)) (o : T.Orbit g (n g) (1+ν.val)),
          Nonempty (WP.V5.Stage1.TrueCutExpectation.NumericBadRoot (T.cut o) ((g-6:ℕ):ℝ)) ∧
          ∃ τ : Fin (1+ν.val) → H.Primitive g (n g) X,
            T.orbitMem o X τ ∧ τ (ι 0) = γ.val ∧
            (∑ e ∈ Finset.univ.filter (· ∉ Set.range ι), H.length (τ e)) ≤ 40*(S+R+1)) :
    Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      ((pantsEnergyCount H X (1/4 - a*(cuspScale g (n g))^2) -
        originalMovingGoodThresholdCount AC Cuts W n a a g X : ℕ) : ℝ≥0∞)
          ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  let c (g : ℕ) := cuspScale g (n g)
  let S (g : ℕ) := edgeWaistCutoff a (c g)
  let R (g : ℕ) := edgeGoodRadius g (c g)
  let L (g : ℕ) := 40*(S g+R g+1)
  let I (g : ℕ) (_ : Fin 1) := Icc 0 (S g)
  let Allowed (g : ℕ) (ν : Fin 3) (_ : Fin 1 ↪ Fin (1+ν.val))
      (o : T.Orbit g (n g) (1+ν.val)) :=
    Nonempty (WP.V5.Stage1.TrueCutExpectation.NumericBadRoot (T.cut o) ((g-6:ℕ):ℝ))
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hOneSide := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc hPos
  have hSLog := (moving_edge_cutoff_sublog c hOneSide hLog a ha).tendsto_div_nhds_zero
  have hRLog := (WP.V5.Stage1.CriticalMovingNumerics.edge_radius_numerical_proved n hc hclog).1
  have hOneLog : Tendsto (fun g : ℕ => (1 : ℝ) / Real.log (g:ℝ)) atTop (𝓝 0) := by
    have hAt : Tendsto (fun g : ℕ => Real.log (g:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hAt
  have hLLog : Tendsto (fun g => L g/Real.log (g:ℝ)) atTop (𝓝 0) := by
    simpa only [L,add_div,mul_div_assoc,add_zero,mul_zero] using
      ((hSLog.add hRLog).add hOneLog).const_mul 40
  have hSmall : ∀ᶠ g in atTop, a*(c g)^2 < 1/4 := by
    have h := (hc.pow 2).const_mul a
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at h
    exact h.eventually (eventually_lt_nhds (by norm_num))
  have hNonnegative : ∀ᶠ g in atTop, 0 ≤ S g ∧ 0 ≤ R g := by
    filter_upwards [hPos,hSmall] with g hp ht
    exact ⟨(actual_waist_threshold_exact a (c g) ha hp ht).1.le,by
      change 0 < c g at hp
      unfold R edgeGoodRadius edgeRadius edgeTransition
      positivity⟩
  have hL : ∀ᶠ g in atTop, 0 ≤ L g ∧ S g ≤ L g := by
    filter_upwards [hNonnegative] with g h
    dsimp only [L]
    constructor <;> linarith only [h.1,h.2]
  have hn : ∀ᶠ g in atTop, 1 ≤ n g ∧ (n g : ℝ) ≤ 1 * Real.sqrt g := by
    filter_upwards [hPos,hc.eventually (Iio_mem_nhds zero_lt_one),eventually_ge_atTop (1 : ℕ)]
      with g hp hsmall hg
    have hgs : 0 < Real.sqrt (g:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < g by omega))
    refine ⟨?_,?_⟩
    · by_contra! h
      have hz : n g = 0 := by omega
      simp [cuspScale,hz] at hp
    · change (n g : ℝ) / Real.sqrt g < 1 at hsmall
      exact ((div_lt_iff₀ hgs).mp hsmall).le
  have hRate := moving_marked_witness_tendsto_zero_of_growing_complexity T MI 1 (by decide)
    n 1 one_pos hn I L L (hL.mono fun _ h => h.1) hLLog
      (hL.mono fun _ h _ _ hj => ⟨hj.1,hj.2.trans h.2⟩)
      (Eventually.of_forall fun _ => le_rfl) Allowed (fun g => (g-6:ℕ))
      ((eventually_ge_atTop (6 : ℕ)).mono fun g hg => by rw [Nat.ceil_natCast]; omega)
      (Eventually.of_forall fun _ _ _ _ h => h)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRate
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hPos,hSmall,hWitness,eventually_ge_atTop (2 : ℕ)] with g hp ht hw hg
  dsimp only at hw
  have hg₁ : 1 ≤ g := by omega
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  apply lintegral_mono
  intro X
  let Good := originalMovingGoodThresholdBin AC Cuts W n hg₁ hs X a a
  let Full := H.shortPlanar X 2 (S g)
  let l := sourceLift W g (n g) hs X
  let U := {p : OrderedTuple T (r:=1) X (S g) // ∀ i, H.length (p.val.val i) ∈ I g i}
  let bad (p : U) := p.val.val.val 0 ∉ Good
  let f (γ : ↥(Full \ Good)) : {p : U // bad p} := by
    have hm := Finset.mem_sdiff.mp γ.property
    let p : H.OrderedPlanarTuple X 2 (S g) 1 :=
      ⟨fun _ => γ.val,fun _ _ _ => Subsingleton.elim _ _,fun _ => hm.1⟩
    have hDis (i j : Fin 1) (hne : i ≠ j) : T.disjoint (p.val i) (p.val j) :=
      False.elim (hne (Subsingleton.elim i j))
    have hI : H.length γ.val ∈ Icc 0 (S g) :=
      ⟨(H.length_pos _).le,((H.mem_shortPlanar X 2 _ _).mp hm.1).1⟩
    exact ⟨⟨⟨p,hDis⟩,fun _ => hI⟩,hm.2⟩
  have hInj : Function.Injective f := by
    intro γ β he
    exact Subtype.ext (congrArg (fun p : {p : U // bad p} => p.val.val.val.val 0) he)
  change ((pantsEnergyCount H X (1/4 - a*(c g)^2) -
    originalMovingGoodThresholdCount AC Cuts W n a a g X : ℕ) : ℝ≥0∞) ≤ _
  rw [moving_model_count_eq_card n X a ha hp ht, good_threshold_count_eq AC Cuts W n hg₁ hs,
    ← Finset.card_sdiff_of_subset (original_good_threshold_subset AC Cuts W n hg₁ hs X a a)]
  have hCast : ((Full \ Good).card : ℝ≥0∞) ≤ (Nat.card {p : U // bad p} : ℝ≥0∞) := by
    apply Nat.cast_le.mpr
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f hInj
  refine hCast.trans (rejected_disjoint_tuples_le_moving_marked_witness_count T (Allowed g)
    (I g) (L g) (S g) X bad ?_)
  intro p hpBad
  let γ : ↥Full := ⟨p.val.val.val 0,p.val.val.property.2 0⟩
  have hBad : ¬ originalMovingPantsGood AC Cuts hg₁ X (S g) l (R g) γ := by
    intro hGood
    exact hpBad ((mem_originalMovingGoodBin AC Cuts hg₁ X (S g) l (R g)
      (I g 0) γ.val).mpr ⟨p.property 0,γ.property,hGood⟩)
  obtain ⟨ν,ι,o,ho,τ,hτ,hγ,hNew⟩ := hw hg₁ hs X γ hBad
  exact ⟨⟨ν,ι,⟨o,ho⟩⟩,τ,hτ,fun i => (Subsingleton.elim (0 : Fin 1) i) ▸ hγ,hNew⟩

end WP.V5.Stage1.LiteralCutTransplant
