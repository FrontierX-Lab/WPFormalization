import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeOriginalRejection
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingMixedTupleDiscard
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOriginalGoodCatalogue
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOriginalCountMatching
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingCountProbability
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeWitnessGrowingBox
import Papers.WP.Proof.Spectral.Scalar.EdgeRadiusNumerical

/-! The original (K.12) normalized mixed discarded moments vanish on the
same WP surfaces with the physical good-pants and length windows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory Asymptotics WP.External WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.HeckeProfileProof WP.V5.Spectral.HeckeScalarProof
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Critical.DisjointPants WP.V5.Stage1.TrueCutExpectation
open scoped BigOperators ENNReal NNReal _root_.Topology Classical

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,uT} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
  (n : ℕ → ℕ)
  (l : ∀ g, WP.Stable g (n g) → ∀ X : G.Moduli g (n g) (fun _ => 0),
    SL2Lift (sourceDeck (A.model g (n g) X).surface))

include MI in
private theorem wp_moving_original_numeric_witness_limit_at_radius
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (R : ℕ → ℝ) (hR : ∀ᶠ g in atTop, 0 ≤ R g)
    (hRLog : Tendsto (fun g => R g / Real.log (g : ℝ)) atTop (𝓝 0))
    (a₀ : ℝ) (ha₀ : 0 < a₀) (r : ℕ) (hr : 1 ≤ r) (J : ℕ → Fin r → Set ℝ)
    (hWindows : ∀ᶠ g in atTop, ∀ i, J g i ⊆ Icc 0 (edgeWaistCutoff a₀ (cuspScale g (n g)))) :
    Tendsto (fun g => ∫⁻ X, movingMarkedWitnessCount T
      (fun _ _ q => Nonempty (NumericBadRoot (T.cut q) 1)) (J g)
      (4*(edgeWaistCutoff a₀ (cuspScale g (n g))+ (2*R g+1))) X
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  let c (g : ℕ) := cuspScale g (n g)
  let S g := edgeWaistCutoff a₀ (c g)
  let B g := 4*(S g+(2*R g+1))
  let W (g : ℕ) (ν : Fin 3) (_ : Fin r ↪ Fin (r+ν.val)) (q : T.Orbit g (n g) (r+ν.val)) :=
    Nonempty (NumericBadRoot (T.cut q) 1)
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hc' : Tendsto c atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc hPos
  have hEnd := ((waist_threshold_scale_tendsto a₀).comp hc').eventually
    (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num))
  have hRange : ∀ᶠ g in atTop, 0 ≤ S g ∧ 0 ≤ R g := by
    filter_upwards [hPos,hEnd,hR] with g hg ht hRg
    exact ⟨(actual_waist_threshold_exact _ _ ha₀ hg ht).1.le, hRg⟩
  have hn : ∀ᶠ g in atTop, 1 ≤ n g ∧ (n g:ℝ) ≤ 1*Real.sqrt g := by
    filter_upwards [hPos,hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
      eventually_ge_atTop 1] with g hPos hSmall hg
    have hn : 1 ≤ n g := by
      by_contra! hn
      have hz : n g = 0 := by omega
      simp [cuspScale,hz] at hPos
    have hSqrt : 0 < Real.sqrt (g:ℝ) := by positivity
    exact ⟨hn,((div_lt_iff₀ hSqrt).mp hSmall).le⟩
  have hDen := tendsto_inv_atTop_zero.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hSR := (moving_edge_waist_cutoff_sublog c hc' hLog a₀ ha₀).tendsto_div_nhds_zero
  have hL : Tendsto (fun g => B g/Real.log (g:ℝ)) atTop (𝓝 0) := by
    have h := ((hSR.add (hRLog.const_mul 2)).add hDen).const_mul 4
    simp only [mul_zero,add_zero] at h
    apply h.congr
    intro g
    dsimp [B]
    ring
  exact moving_marked_witness_tendsto_zero_of_complex_component T MI r hr n 1 zero_lt_one
    hn J B B (hRange.mono (fun g ⟨hs,hr⟩ => by dsimp [B]; positivity)) hL
    ((hRange.and hWindows).mono (fun g ⟨⟨hs,hr⟩,hI⟩ i s hs' => by
      have h := hI i hs'
      exact ⟨h.1,h.2.trans (by dsimp [B]; linarith)⟩))
    (Eventually.of_forall fun _ => le_rfl) W 1 (Eventually.of_forall fun _ _ _ _ h => h)

include MI in
private theorem wp_moving_original_numeric_witness_limit
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (a₀ : ℝ) (ha₀ : 0 < a₀) (r : ℕ) (hr : 1 ≤ r) (J : ℕ → Fin r → Set ℝ)
    (hWindows : ∀ᶠ g in atTop, ∀ i, J g i ⊆ Icc 0 (edgeWaistCutoff a₀ (cuspScale g (n g)))) :
    Tendsto (fun g => ∫⁻ X, movingMarkedWitnessCount T
      (fun _ _ q => Nonempty (NumericBadRoot (T.cut q) 1)) (J g)
      (4*(edgeWaistCutoff a₀ (cuspScale g (n g))+ (2*edgeGoodRadius g (cuspScale g (n g))+1))) X
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  let R g := edgeGoodRadius g (cuspScale g (n g))
  have hR : ∀ᶠ g in atTop, 0 ≤ R g := by
    filter_upwards [(original_moving_log_waist_regime n hc hclog).1] with g hg
    unfold R edgeGoodRadius edgeRadius edgeTransition
    positivity
  exact wp_moving_original_numeric_witness_limit_at_radius MI n hc hclog R hR
    (WP.V5.Stage1.CriticalMovingNumerics.edge_radius_numerical_proved n hc hclog).1
    a₀ ha₀ r hr J hWindows

include RG MI in
/-- The mixed (K.12) loss of the paper's actual good pants vanishes for
every fixed collection of disjoint positive deficit bins, with the
original cutoff, radius, and normalized WP measure. -/
theorem wp_moving_original_good_mixed_discard
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    {d : ℕ} (a₀ : ℝ) (a b : Fin d → ℝ)
    (ha₀ : 0 < a₀) (hMin : ∀ i, a₀ ≤ a i) (hab : ∀ i, a i < b i)
    (hDis : Pairwise (fun i j => Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))))
    (α : Fin d → ℕ) :
    Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      let c := cuspScale g (n g)
      ((windowCount T X (edgeWaistCutoff a₀ c) (fun j =>
        let i := (movingBinSlot α j).1
        Ioc (edgeWaistCutoff (b i) c) (edgeWaistCutoff (a i) c)) -
        ∏ i, (originalMovingGoodCounts AC Cuts n l a₀ a b g X i).descFactorial (α i) : ℕ) : ℝ≥0∞)
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  let r := Fintype.card (Σ i : Fin d,Fin (α i))
  let c (g : ℕ) := cuspScale g (n g)
  let S g := edgeWaistCutoff a₀ (c g)
  let R g := edgeGoodRadius g (c g)
  let I g (i : Fin d) := Ioc (edgeWaistCutoff (b i) (c g)) (edgeWaistCutoff (a i) (c g))
  let J g (j : Fin r) := I g (movingBinSlot α j).1
  let B g := 4*(S g+(2*R g+1))
  let W (g : ℕ) (ν : Fin 3) (_ : Fin r ↪ Fin (r+ν.val)) (q : T.Orbit g (n g) (r+ν.val)) :=
    Nonempty (NumericBadRoot (T.cut q) 1)
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hc' : Tendsto c atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc hPos
  have hSmall (t : ℝ) : ∀ᶠ g in atTop, t*(c g)^2 < 1/4 :=
    ((waist_threshold_scale_tendsto t).comp hc').eventually
      (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num))
  have hRange : ∀ᶠ g in atTop, 0 ≤ S g ∧ 0 ≤ R g ∧
      (∀ i,I g i ⊆ Icc 0 (S g)) ∧ Pairwise (fun i j => Disjoint (I g i) (I g j)) := by
    filter_upwards [hPos,hSmall a₀,Filter.eventually_all.mpr (fun i => hSmall (b i))] with g hg ht hb
    have hR : 0 ≤ R g := by unfold R edgeGoodRadius edgeRadius edgeTransition; positivity
    refine ⟨(actual_waist_threshold_exact _ _ ha₀ hg ht).1.le,hR,?_,?_⟩
    · intro i s h
      dsimp only [I] at h
      rw [← moving_edge_model_interval_Ioc _ _ _ (ha₀.trans_le (hMin i)) (hab i) hg (hb i)] at h
      rw [show S g = edgeWaistCutoff a₀ (c g) from rfl,← moving_edge_model_superlevel_Icc _ _ ha₀ hg ht]
      exact ⟨h.1,(hMin i).trans h.2.1⟩
    · intro i j hij
      apply Set.disjoint_left.mpr
      intro s hi hj
      dsimp only [I] at hi hj
      rw [← moving_edge_model_interval_Ioc _ _ _ (ha₀.trans_le (hMin i)) (hab i) hg (hb i)] at hi
      rw [← moving_edge_model_interval_Ioc _ _ _ (ha₀.trans_le (hMin j)) (hab j) hg (hb j)] at hj
      exact Set.disjoint_left.mp (hDis hij) hi.2 hj.2
  let Ω g := G.Moduli g (n g) (fun _ => 0)
  let loss g (X : Ω g) : ℕ :=
    windowCount T X (S g) (J g) -
      ∏ i, (originalMovingGoodCounts AC Cuts n l a₀ a b g X i).descFactorial (α i)
  change Tendsto (fun g => ∫⁻ X : Ω g, (loss g X : ℝ≥0∞) ∂wpProbability G g (n g)) atTop (𝓝 0)
  have hLossCard {g : ℕ} (hg : 2 ≤ g) (hR : 0 ≤ R g)
      (hDis : Pairwise (fun i j => Disjoint (I g i) (I g j))) (X : Ω g) :
      loss g X =
        Nat.card {p : {p : OrderedTuple T (r:=r) X (S g) //
          ∀ j, H.length (p.val.val j) ∈ J g j} //
          ¬∀ j,p.val.val.val j ∈ originalMovingGoodBin AC Cuts (by omega : 1 ≤ g)
            X (S g) (l g (by unfold WP.Stable; omega) X) (R g) (J g j)} := by
    have hg₁ : 1 ≤ g := by omega
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    simpa only [loss,originalMovingGoodCounts,dite_eq_left hg₁,dite_eq_left hs,S,R,I,J,c] using
      moving_edge_original_good_mixed_loss_eq_rejected_tuple_card AC Cuts hg₁ X
        (l g hs X) (S g) (R g) hR (I g) hDis α
  by_cases hr : 1 ≤ r
  · have hMajor := wp_moving_original_numeric_witness_limit MI n hc hclog a₀ ha₀ r hr J
      (hRange.mono (fun g ⟨_,_,hI,_⟩ i => hI (movingBinSlot α i).1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajor
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop (2:ℕ),hRange] with g hg ⟨hS,hR,hI,hDis⟩
    refine lintegral_mono (fun X => ?_)
    rw [hLossCard hg hR hDis]
    simpa only [W,B] using moving_edge_original_rejected_tuple_count_le AC Cuts RG X
      (S g) (R g) (l g (by unfold WP.Stable; omega) X) hg hS hR (J g)
  · have hr₀ : r = 0 := by omega
    have : IsEmpty (Fin r) := by rw [hr₀]; infer_instance
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ),hRange] with g hg ⟨hS,hR,hI,hDis⟩
    rw [←lintegral_zero (μ := wpProbability G g (n g))]
    apply lintegral_congr
    intro X
    rw [hLossCard hg hR hDis]
    have : IsEmpty {p : {p : OrderedTuple T (r:=r) X (S g) //
        ∀ j, H.length (p.val.val j) ∈ J g j} //
        ¬∀ j,p.val.val.val j ∈ originalMovingGoodBin AC Cuts (by omega : 1 ≤ g)
          X (S g) (l g (by unfold WP.Stable; omega) X) (R g) (J g j)} :=
      ⟨fun p => p.property (fun j => isEmptyElim j)⟩
    simp

include RG MI in
/-- The actual original first discard at any nonnegative sublogarithmic
radius, including the longer observation radius of K.4. -/
theorem wp_moving_original_good_threshold_discard_at_radius
    {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (R : ℕ → ℝ) (hR : ∀ᶠ g in atTop, 0 ≤ R g)
    (hRLog : Tendsto (fun g => R g / Real.log (g : ℝ)) atTop (𝓝 0))
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      ((pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2) -
        originalMovingGoodThresholdCountAtRadius AC Cuts W n R a a g X : ℕ) : ℝ≥0∞)
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  let c (g : ℕ) := cuspScale g (n g)
  let S g := edgeWaistCutoff a (c g)
  let J g (_ : Fin 1) := Icc 0 (S g)
  have hMajor := wp_moving_original_numeric_witness_limit_at_radius MI n hc hclog R hR hRLog a ha 1 le_rfl J
    (Eventually.of_forall fun _ _ => subset_rfl)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajor
    (Eventually.of_forall fun _ => bot_le) ?_
  obtain ⟨hPos,_⟩ := original_moving_log_waist_regime n hc hclog
  have hc' : Tendsto c atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc hPos
  have hEnd := ((waist_threshold_scale_tendsto a).comp hc').eventually
    (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num))
  filter_upwards [eventually_ge_atTop (2:ℕ),hPos,hEnd,hR] with g hg hcPos ht hRg
  have hg₁ : 1 ≤ g := by omega
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  have hS : 0 ≤ S g := (actual_waist_threshold_exact _ _ ha hcPos ht).1.le
  let K (i : Fin 1) := Icc 0 (S g)
  let α : Fin 1 → ℕ := fun _ => 1
  have hDis : Pairwise (fun i j : Fin 1 => Disjoint (K i) (K j)) :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  apply lintegral_mono
  intro X
  let L := sourceLift W g (n g) hs X
  have hCard := moving_edge_original_good_mixed_loss_eq_rejected_tuple_card AC Cuts hg₁ X
    L (S g) (R g) hRg K hDis α
  have hr : Fintype.card (Σ i : Fin 1,Fin (α i)) = 1 := by simp [α,Fintype.card_sigma]
  -- The unique ordered singleton slot has the identical closed waist window.
  simp only [Fin.prod_univ_one,α,Nat.descFactorial_one] at hCard
  let D := originalMovingGoodBin AC Cuts hg₁ X (S g) L (R g) (K 0)
  have hGood : originalMovingGoodThresholdCountAtRadius AC Cuts W n R a a g X = D.card := by
    simp only [originalMovingGoodThresholdCountAtRadius,dite_eq_left hg₁,dite_eq_left hs]
    rfl
  have hWindow : windowCount T X (S g) (J g) =
      pantsEnergyCount H X (1/4-a*(c g)^2) :=
    moving_edge_one_window_eq_model_count T X ha hcPos ht
  have hPoint := moving_edge_original_rejected_tuple_count_le AC Cuts RG X (S g) (R g) L hg hS hRg (J g)
  have hSameSlots {r : ℕ} (hr : r = 1) :
      windowCount T (r:=r) X (S g) (fun _ => Icc 0 (S g)) - D.card =
        Nat.card {p : {p : OrderedTuple T (r:=r) X (S g) //
          ∀ j,H.length (p.val.val j) ∈ Icc 0 (S g)} // ¬∀ j,p.val.val.val j ∈ D} := by
    cases hr
    exact hCard
  change ((pantsEnergyCount H X (1/4-a*(c g)^2) -
    originalMovingGoodThresholdCountAtRadius AC Cuts W n R a a g X : ℕ) : ℝ≥0∞) ≤ _
  rw [hGood,←hWindow,hSameSlots rfl]
  exact hPoint

include RG MI in
/-- The asymptotic conclusion of (K.12) on the original closed tail,
for the actual good catalogue used by (K.18). -/
theorem wp_moving_original_good_threshold_discard
    {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      ((pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2) -
        originalMovingGoodThresholdCount AC Cuts W n a a g X : ℕ) : ℝ≥0∞)
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  let R g := edgeGoodRadius g (cuspScale g (n g))
  have hR : ∀ᶠ g in atTop, 0 ≤ R g := by
    filter_upwards [(original_moving_log_waist_regime n hc hclog).1] with g hg
    unfold R edgeGoodRadius edgeRadius edgeTransition
    positivity
  exact wp_moving_original_good_threshold_discard_at_radius AC Cuts RG MI n W hc hclog R hR
    (WP.V5.Stage1.CriticalMovingNumerics.edge_radius_numerical_proved n hc hclog).1 a ha

include Cuts RG MI l in
/-- The joint Poisson law of the actual model bins with the (K.12)
mixed loss discharged under the original moving cusp assumptions. -/
theorem wp_moving_model_mixed_poisson_of_original_catalogue
    (W : SourceBundle A AC.complete_domain)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    {d : ℕ} (a₀ : ℝ) (a b : Fin d → ℝ)
    (ha₀ : 0 < a₀) (hMin : ∀ i,a₀ ≤ a i) (hab : ∀ i,a i < b i)
    (hDis : Pairwise (fun i j => Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)))) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X i => let c := cuspScale g (n g)
        pantsEnergyCount H X (1/4-a i*c^2)-pantsEnergyCount H X (1/4-b i*c^2))
      (productPoissonMeasure (fun i => Real.toNNReal
        (edgeIntensityConstant/a i-edgeIntensityConstant/b i))) id :=
  wp_moving_model_mixed_poisson_of_original_good_loss AC Cuts n l a₀ a b W MI hc
    (original_moving_log_waist_regime n hc hclog).1 (original_moving_log_waist_regime n hc hclog).2
    ha₀ hMin hab hDis (wp_moving_original_good_mixed_discard AC Cuts RG MI n l hc hclog a₀ a b
      ha₀ hMin hab hDis)

end WP.V5.Stage1.LiteralCutTransplant
