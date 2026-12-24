import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.K17OriginalDiscardEvent
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOriginalMixedDiscard
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeMarkedWindowRate
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! A quantitative bound for the original lost pants from actual marked cuts. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory Asymptotics WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Local.CoreSL
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.LeafNeighborhood
open WP.V5.PreassignedCut WP.V5.Critical.DisjointPants
open WP.V5.Spectral WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.V5.Stage1.TrueCutExpectation WP.V5.Spectral.HeckeProfileProof
open WP.Probability

universe u v w uT

section Rates

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, uT} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B)

private theorem enlarge_witness_constant (D m : ℝ) (_hD : 0 < D) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ s r u : ℝ, 0 ≤ s → 0 ≤ r → 0 ≤ u →
      D * Real.exp (9 * (4 * (s + (2 * r + 1)) + 1)) * s ^ 2 * u ≤
        C * Real.exp (C * (s + r + 1)) * (1 + s + r) ^ C * u * m := by
  let C := max 72 (D / m)
  have hc : 72 ≤ C := le_max_left _ _
  have hC : 0 < C := by linarith
  refine ⟨C, hC, ?_⟩
  intro s r u hs hr hu
  have hd : D ≤ C * m := (div_le_iff₀ hm).mp (le_max_right _ _)
  have h1 : 1 ≤ 1 + s + r := by linarith
  have hex : Real.exp (9 * (4 * (s + (2 * r + 1)) + 1)) ≤ Real.exp (C * (s + r + 1)) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ s + r + 1)]
  have hs2 : s ^ 2 ≤ (1 + s + r) ^ C := by
    calc
      _ ≤ (1 + s + r) ^ 2 := pow_le_pow_left₀ hs (by linarith) _
      _ = (1 + s + r) ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  calc
    _ ≤ C * m * Real.exp (C * (s + r + 1)) * (1 + s + r) ^ C * u :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hd hex (by positivity) (by positivity)) hs2
          (by positivity) (by positivity)) hu
    _ = _ := by ring

private theorem original_window_rejections_le
    (RG : MulticurveRestrictionGeometry G H T) {g n : ℕ} (hg : 2 ≤ g)
    (X : G.Moduli g n (fun _ => 0))
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    let I (_ : Fin 1) := Icc 0 S
    let D := originalMovingGoodBin AC Cuts (by omega : 1 ≤ g) X S l R (I 0)
    ((windowCount T X S I - D.card : ℕ) : ℝ≥0∞) ≤
      movingMarkedWitnessCount T (fun _ _ q => Nonempty (NumericBadRoot (T.cut q) 1))
        I (4 * (S + (2 * R + 1))) X := by
  let I (_ : Fin 1) := Icc 0 S
  let D := originalMovingGoodBin AC Cuts (by omega : 1 ≤ g) X S l R (I 0)
  let α : Fin 1 → ℕ := fun _ => 1
  have hd : Pairwise (fun i j => Disjoint (I i) (I j)) :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  have hh := moving_edge_original_good_mixed_loss_eq_rejected_tuple_card AC Cuts
    (by omega : 1 ≤ g) X l S R hR I hd α
  simp only [Fin.prod_univ_one, α, Nat.descFactorial_one] at hh
  have _hr : Fintype.card (Σ i : Fin 1, Fin (α i)) = 1 := by simp [α, Fintype.card_sigma]
  have hEq {r : ℕ} (h : r = 1) :
      windowCount T (r := r) X S (fun _ => Icc 0 S) - D.card =
        Nat.card {p : {p : OrderedTuple T (r := r) X S //
          ∀ j, H.length (p.val.val j) ∈ Icc 0 S} // ¬∀ j, p.val.val.val j ∈ D} := by
    cases h
    exact hh
  change ((windowCount T X S (fun _ : Fin 1 => Icc 0 S) - D.card : ℕ) : ℝ≥0∞) ≤ _
  rw [hEq rfl]
  exact moving_edge_original_rejected_tuple_count_le AC Cuts RG X S R l hg hS hR I

set_option maxHeartbeats 2400000 in
-- Count rejected singleton slots by the physical marked cuts before dividing by the mean.
private theorem sublog_loss_from_cuts
    (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => Real.log (1 / cuspScale g (n g))) =o[atTop]
      (fun g => Real.log (g : ℝ)))
    (R width : ℕ → ℝ)
    (hRadius : ∀ᶠ g in atTop, 0 ≤ R g ∧ 0 ≤ width g)
    (hRawSub : Tendsto (fun g => R g / Real.log (g : ℝ)) atTop (𝓝 0))
    (hWidthSub : Tendsto (fun g => width g / Real.log (g : ℝ)) atTop (𝓝 0))
    (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun g =>
        let c := cuspScale g (n g)
        let S := edgeWaistCutoff a c
        let R' := R g + width g + 1
        ENNReal.ofReal (C * Real.exp (C * (S + R' + 1)) * (1 + S + R') ^ C *
          (g : ℝ) ^ (-1 / 2 : ℝ)) *
          ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
            (pantsEnergyCount H X (1/4 - a * c^2) : ℝ≥0∞) ∂wpProbability G g (n g))
        atTop (𝓝 0) ∧
      ∀ᶠ g in atTop,
        let c := cuspScale g (n g)
        let S := edgeWaistCutoff a c
        let R' := R g + width g + 1
        (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
          ((pantsEnergyCount H X (1/4 - a * c^2) -
            originalMovingGoodThresholdCountAtRadius AC Cuts W n (fun j => R j + width j + 1) a
              a g X : ℕ) : ℝ≥0∞)
            ∂wpProbability G g (n g)) ≤
          ENNReal.ofReal (C * Real.exp (C * (S + R' + 1)) * (1 + S + R') ^ C * (g : ℝ) ^ (-1 / 2
            : ℝ)) *
            ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
              (pantsEnergyCount H X (1 / 4 - a * c ^ 2) : ℝ≥0∞) ∂wpProbability G g (n g) := by
  let c (g : ℕ) := cuspScale g (n g)
  let S g := edgeWaistCutoff a (c g)
  let R' g := R g + width g + 1
  let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := pantsEnergyCount H X (1/4-a*(c g)^2)
  have hNear := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc hPos
  have hSmall := ((waist_threshold_scale_tendsto a).comp hNear).eventually
    (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num))
  have hN : ∀ᶠ g in atTop, 1 ≤ n g ∧ (n g : ℝ) ≤ 1 * Real.sqrt g := by
    have hNt := WP.V5.Spectral.ActualMovingTests.weak_moving_cusps_tendsto n hPos hLog
    filter_upwards [hNt.eventually_ge_atTop (1 : ℕ), hc.eventually_lt_const zero_lt_one,
      eventually_ge_atTop (2 : ℕ)] with g hn hp hg
    have hG : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
    exact ⟨hn, ((div_lt_iff₀ (Real.sqrt_pos.mpr hG)).mp hp).le⟩
  obtain ⟨D, hD, hBound⟩ := moving_marked_one_waist_expectation_rate T MI n 1 one_pos hN
  let m := (edgeIntensityConstant / a) / 2
  have hLim : 0 < edgeIntensityConstant / a := by unfold edgeIntensityConstant; positivity
  have hm : 0 < m := half_pos hLim
  obtain ⟨C, hC, hConst⟩ := enlarge_witness_constant D m hD hm
  let ε (g : ℕ) := ENNReal.ofReal (C*Real.exp (C*(S g+R' g+1))*(1+S g+R' g)^C*(g:ℝ)^(-1/2:ℝ))
  have hNonneg : ∀ᶠ g in atTop, 0 ≤ S g ∧ 0 ≤ R g ∧ 0 ≤ width g := by
    filter_upwards [hPos, hSmall, hRadius] with g hp ht hr
    exact ⟨(actual_waist_threshold_exact _ _ ha hp ht).1.le, hr⟩
  have hError : Tendsto ε atTop (𝓝 0) := by
    have h := fixed_positive_border_K11_bound_tendsto_zero S R width C hC hNonneg
      (moving_edge_waist_cutoff_sublog c hNear hLog a ha).tendsto_div_nhds_zero hRawSub hWidthSub
    simpa only [ε, R', show (-(1/2:ℝ))=(-1/2:ℝ) by norm_num] using h
  have hMean := moving_edge_full_model_mean T MI n hc hPos hLog a ha
  have hProduct : Tendsto (fun g => ε g * ∫⁻ X, (Z g X : ℝ≥0∞) ∂wpProbability G g (n g)) atTop
    (𝓝 0) := by
    have h := ENNReal.Tendsto.mul hError (Or.inr ENNReal.ofReal_ne_top) hMean (Or.inr
      ENNReal.zero_ne_top)
    simpa only [zero_mul] using h
  have hLow := hMean.eventually (lt_mem_nhds
    ((ENNReal.ofReal_lt_ofReal_iff hLim).mpr (half_lt_self hLim)))
  refine ⟨C, hC, hProduct, ?_⟩
  have hStep : ∀ᶠ g in atTop,
      (∫⁻ X, ((Z g X - originalMovingGoodThresholdCountAtRadius AC Cuts W n R' a a g X : ℕ) :
        ℝ≥0∞)
        ∂wpProbability G g (n g)) ≤ ε g * ∫⁻ X, (Z g X : ℝ≥0∞) ∂wpProbability G g (n g) := by
    filter_upwards [hBound, hPos, hSmall, hNonneg, hLow, eventually_ge_atTop (2 : ℕ)]
      with g hB hp ht hNon hLow hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    have h₁ : 1 ≤ g := by omega
    let l := sourceLift W g (n g) hs
    let J (_ : Fin 1) := Icc 0 (S g)
    have hR : 0 ≤ R' g := by
      unfold R'
      linarith [hNon.2.1, hNon.2.2]
    have hS := hNon.1
    let L := 4 * (S g + (2 * R' g + 1))
    refine le_trans ?_ ((hB (S g) L L hS (by dsimp [L]; linarith) le_rfl).trans ?_)
    · apply lintegral_mono
      intro X
      let Good := originalMovingGoodBin AC Cuts h₁ X (S g) (l X) (R' g) (J 0)
      have hGood : originalMovingGoodThresholdCountAtRadius AC Cuts W n R' a a g X = Good.card
        := by
        simp only [originalMovingGoodThresholdCountAtRadius, dite_eq_left h₁, dite_eq_left hs]
        rfl
      have hWindow : windowCount T X (S g) J = Z g X :=
        moving_edge_one_window_eq_model_count T X ha hp ht
      change ((Z g X - originalMovingGoodThresholdCountAtRadius AC Cuts W n R' a a g X : ℕ) :
        ℝ≥0∞) ≤ _
      rw [hGood, ← hWindow]
      exact original_window_rejections_le AC Cuts RG hg X (l X) (S g) (R' g) hS hR
    · refine (ENNReal.ofReal_le_ofReal
        (hConst (S g) (R' g) ((g : ℝ) ^ ((-1 : ℝ) / 2)) hS hR (by positivity))).trans ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' le_rfl hLow.le
  exact hStep

private theorem window_loss_from_cuts
    (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop)
    (a : ℝ) (ha : 0 < a)
    :
    ∃ C : ℝ, 0 < C ∧ ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
      Tendsto (fun g => wpProbability G g (n g) (E g)) atTop (𝓝 0) ∧
      Tendsto (fun g =>
        let c := cuspScale g (n g)
        let S := edgeWaistCutoff a c
        let R' := edgeGoodRadius g c
        ENNReal.ofReal (C * Real.exp (C * (S + R' + 1)) * (1 + S + R') ^ C *
          (g : ℝ) ^ (-1 / 2 : ℝ)) *
          ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
            (pantsEnergyCount H X (1/4 - a * c^2) : ℝ≥0∞) ∂wpProbability G g (n g))
        atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∀ (hg : 2 ≤ g) (hs : WP.Stable g (n g)),
        let c := cuspScale g (n g)
        let S := edgeWaistCutoff a c
        let R' := edgeGoodRadius g c
        E g = originalK17DiscardSet AC Cuts W (by omega) hs a c ∧
        MeasurableSet (E g) ∧
        wpProbability G g (n g) (E g) ≤
          ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
            ((pantsEnergyCount H X (1/4 - a * c^2) -
              originalMovingGoodThresholdCount AC Cuts W n a a g X : ℕ) : ℝ≥0∞)
              ∂wpProbability G g (n g) ∧
        (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
          ((pantsEnergyCount H X (1/4 - a * c^2) -
            originalMovingGoodThresholdCount AC Cuts W n a a g X : ℕ) : ℝ≥0∞)
            ∂wpProbability G g (n g)) ≤
          ENNReal.ofReal (C*Real.exp (C*(S+R'+1))*(1+S+R')^C*(g:ℝ)^(-1/2:ℝ)) *
            ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
              (pantsEnergyCount H X (1 / 4 - a * c ^ 2) : ℝ≥0∞) ∂wpProbability G g (n g) := by
  let c (g : ℕ) := cuspScale g (n g)
  let S g := edgeWaistCutoff a (c g)
  let R g := edgeRadius g (c g)
  let width g := edgeTransition (c g)
  let R' g := edgeGoodRadius g (c g)
  let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := pantsEnergyCount H X (1/4-a*(c g)^2)
  let E (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    if hg : 2 ≤ g then originalK17DiscardSet AC Cuts W (by omega)
      (by unfold WP.Stable; omega) a (c g) else ∅
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hNear := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc hPos
  have hSmall := ((waist_threshold_scale_tendsto a).comp hNear).eventually
    (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num))
  have hNonneg : ∀ᶠ g in atTop, 0 ≤ S g ∧ 0 ≤ R g ∧ 0 ≤ width g := by
    filter_upwards [hPos,hSmall] with g hP ht
    refine ⟨(actual_waist_threshold_exact _ _ ha hP ht).1.le,?_,?_⟩
    · unfold R edgeRadius; positivity
    · unfold width edgeTransition; positivity
  have hRsub := (WP.V5.Stage1.CriticalMovingNumerics.edge_radius_numerical_proved n hc hclog).1
  have hLnonneg (g : ℕ) : 0 ≤ Real.log (g:ℝ) := by
    rcases Nat.eq_zero_or_pos g with h|h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  have hRawSub : Tendsto (fun g => R g/Real.log (g:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (hNonneg.mono fun g h => div_nonneg h.2.1 (hLnonneg g)) ?_ hRsub
    exact hNonneg.mono (fun g h => div_le_div_of_nonneg_right (by
      change R g ≤ R g + width g + 1
      linarith [h.2.2]) (hLnonneg g))
  have hWidthSub : Tendsto (fun g => width g/Real.log (g:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (hNonneg.mono fun g h => div_nonneg h.2.2 (hLnonneg g)) ?_ hRsub
    exact hNonneg.mono (fun g h => div_le_div_of_nonneg_right (by
      change width g ≤ R g + width g + 1
      linarith [h.2.1]) (hLnonneg g))
  obtain ⟨C, hC, hProduct, hLoss⟩ :=
    sublog_loss_from_cuts AC Cuts W RG MI n hc hPos hLog R width
      (hNonneg.mono fun _ h => h.2) hRawSub hWidthSub a ha
  let ε (g : ℕ) := ENNReal.ofReal (C*Real.exp (C*(S g+R' g+1))*(1+S g+R' g)^C*(g:ℝ)^(-1/2:ℝ))
  have hEvent : ∀ᶠ g in atTop, ∀ (hg : 2 ≤ g) (hs : WP.Stable g (n g)),
      E g = originalK17DiscardSet AC Cuts W (by omega) hs a (c g) ∧
      MeasurableSet (E g) ∧
      wpProbability G g (n g) (E g) ≤
        ∫⁻ X, ((Z g X - originalMovingGoodThresholdCount AC Cuts W n a a g X : ℕ) : ℝ≥0∞)
          ∂wpProbability G g (n g) ∧
      (∫⁻ X, ((Z g X - originalMovingGoodThresholdCount AC Cuts W n a a g X : ℕ) : ℝ≥0∞)
        ∂wpProbability G g (n g)) ≤ ε g * ∫⁻ X, (Z g X : ℝ≥0∞) ∂wpProbability G g (n g) := by
    filter_upwards [hLoss, hPos, hSmall] with g hL hp ht
    intro hg hs
    have hE : E g = originalK17DiscardSet AC Cuts W (by omega) hs a (c g) := by
      simp only [E, dite_eq_left hg]
    have h₁ : 1 ≤ g := by omega
    have hMeas := measurableSet_originalK17DiscardSet AC Cuts W h₁ hs a (c g) ha hp ht
    refine ⟨hE, hE ▸ hMeas, ?_, ?_⟩
    · rw [hE, ← lintegral_indicator_one hMeas]
      apply lintegral_mono
      intro X
      by_cases hX : X ∈ originalK17DiscardSet AC Cuts W h₁ hs a (c g)
      · rw [indicator_of_mem hX]
        change (1 : ℝ≥0∞) ≤
          ((Z g X - originalMovingGoodThresholdCount AC Cuts W n a a g X : ℕ) : ℝ≥0∞)
        have hlt : originalMovingGoodThresholdCount AC Cuts W n a a g X < Z g X := by
          simp only [originalMovingGoodThresholdCount, dite_eq_left h₁, dite_eq_left hs]
          exact hX
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hlt)
      · rw [indicator_of_notMem hX]
        exact zero_le
    · exact hL
  refine ⟨C, hC, E, ?_, hProduct, hEvent⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hProduct
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hEvent, eventually_ge_atTop (2 : ℕ)] with g h hG
  have b := h hG (by unfold WP.Stable; omega)
  exact b.2.2.1.trans b.2.2.2

end Rates

theorem joint_sublog_loss
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => Real.log (1 / cuspScale g (n g))) =o[atTop]
      (fun g => Real.log (g : ℝ)))
    (R width : ℕ → ℝ)
    (hRadius : ∀ᶠ g in atTop, 0 ≤ R g ∧ 0 ≤ width g)
    (hRawSub : Tendsto (fun g => R g / Real.log (g : ℝ)) atTop (𝓝 0))
    (hWidthSub : Tendsto (fun g => width g / Real.log (g : ℝ)) atTop (𝓝 0))
    (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun g =>
        let c := cuspScale g (n g)
        let S := edgeWaistCutoff a c
        let R' := R g + width g + 1
        ENNReal.ofReal (C * Real.exp (C * (S + R' + 1)) * (1 + S + R') ^ C *
          (g : ℝ) ^ (-1 / 2 : ℝ)) *
          ∫⁻ X : (G₀).Moduli g (n g) (fun _ => 0),
            (pantsEnergyCount (H₀) X (1/4 - a * c^2) : ℝ≥0∞) ∂wpProbability (G₀) g (n g))
        atTop (𝓝 0) ∧
      ∀ᶠ g in atTop,
        let c := cuspScale g (n g)
        let S := edgeWaistCutoff a c
        let R' := R g + width g + 1
        (∫⁻ X : (G₀).Moduli g (n g) (fun _ => 0),
          ((pantsEnergyCount (H₀) X (1/4 - a * c^2) -
            originalMovingGoodThresholdCountAtRadius (AC₀) (K₀) W₀ n (fun j => R j + width j +
              1) a a g X : ℕ) : ℝ≥0∞)
            ∂wpProbability (G₀) g (n g)) ≤
          ENNReal.ofReal (C * Real.exp (C * (S + R' + 1)) * (1 + S + R') ^ C * (g : ℝ) ^ (-1 / 2
            : ℝ)) *
            ∫⁻ X : (G₀).Moduli g (n g) (fun _ => 0),
              (pantsEnergyCount (H₀) X (1 / 4 - a * c ^ 2) : ℝ≥0∞) ∂wpProbability (G₀) g (n g) :=
  sublog_loss_from_cuts AC₀ K₀ W₀ R₀ μ₀ n hc hPos hLog R width hRadius hRawSub hWidthSub a ha

theorem joint_window_loss
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop)
    (a : ℝ) (ha : 0 < a)
    :
    ∃ C : ℝ, 0 < C ∧ ∃ E : ∀ g, Set ((G₀).Moduli g (n g) (fun _ => 0)),
      Tendsto (fun g => wpProbability (G₀) g (n g) (E g)) atTop (𝓝 0) ∧
      Tendsto (fun g =>
        let c := cuspScale g (n g)
        let S := edgeWaistCutoff a c
        let R' := edgeGoodRadius g c
        ENNReal.ofReal (C * Real.exp (C * (S + R' + 1)) * (1 + S + R') ^ C *
          (g : ℝ) ^ (-1 / 2 : ℝ)) *
          ∫⁻ X : (G₀).Moduli g (n g) (fun _ => 0),
            (pantsEnergyCount (H₀) X (1/4 - a * c^2) : ℝ≥0∞) ∂wpProbability (G₀) g (n g))
        atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∀ (hg : 2 ≤ g) (hs : WP.Stable g (n g)),
        let c := cuspScale g (n g)
        let S := edgeWaistCutoff a c
        let R' := edgeGoodRadius g c
        E g = originalK17DiscardSet (AC₀) (K₀) W₀ (by omega) hs a c ∧
        MeasurableSet (E g) ∧
        wpProbability (G₀) g (n g) (E g) ≤
          ∫⁻ X : (G₀).Moduli g (n g) (fun _ => 0),
            ((pantsEnergyCount (H₀) X (1/4 - a * c^2) -
              originalMovingGoodThresholdCount (AC₀) (K₀) W₀ n a a g X : ℕ) : ℝ≥0∞)
              ∂wpProbability (G₀) g (n g) ∧
        (∫⁻ X : (G₀).Moduli g (n g) (fun _ => 0),
          ((pantsEnergyCount (H₀) X (1/4 - a * c^2) -
            originalMovingGoodThresholdCount (AC₀) (K₀) W₀ n a a g X : ℕ) : ℝ≥0∞)
            ∂wpProbability (G₀) g (n g)) ≤
          ENNReal.ofReal (C*Real.exp (C*(S+R'+1))*(1+S+R')^C*(g:ℝ)^(-1/2:ℝ)) *
            ∫⁻ X : (G₀).Moduli g (n g) (fun _ => 0),
              (pantsEnergyCount (H₀) X (1 / 4 - a * c ^ 2) : ℝ≥0∞) ∂wpProbability (G₀) g (n g) :=
  window_loss_from_cuts AC₀ K₀ W₀ R₀ μ₀ n hc hclog a ha

theorem joint_no_discard_cut
    {g n : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g n)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (ht : a * c ^ 2 < 1 / 4)
    (X : (G₀).Moduli g n (fun _ => 0)) (hX : X ∉ originalK17DiscardSet (AC₀) (K₀) W₀ hg hs a c) :
    let k := pantsEnergyCount (H₀) X (1 / 4 - a * c ^ 2)
    let l := sourceLift W₀ g n hs X
    let Bsurf := (A₀).model g n X
    ∃ (o : (T₀).Orbit g n k) (κ : Fin k → (H₀).Primitive g n X),
      ∃ hκ : (T₀).orbitMem o X κ, ∃ leaf : Fin k → Fin ((T₀).cut o).components,
      (∀ i, PantsLeafData ((T₀).cut o) i (leaf i)) ∧
      Set.range κ = ↑((H₀).shortPlanar X 2 (edgeWaistCutoff a c)) ∧
      (∀ i, modelEnergy ((H₀).length (κ i)) ≤ 1 / 4 - a * c ^ 2) ∧
      let F := cutClasses Bsurf.surface ((AC₀).complete_domain g n X) Bsurf.curves l
        (physicalCut (A₀) X κ)
      let R' := edgeGoodRadius g c
      ∃ (z : Fin k → ℍ) (_hz : ∀ i, z i ∈ cutOpen l.group F),
        (∀ i, sourceImage Bsurf ((AC₀).complete_domain g n X) l F (z i) =
          (((K₀).cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior (((K₀).cut o X κ
            hκ).piece (leaf i)).model) ∧
        Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => R')) ∧
        let V (i : Fin k) := ambientMap l.group F (z i) '' coreNeighborhood l.group F (z i) R'
        Pairwise (fun i j => Disjoint (V i) (V j)) ∧
        ∀ i, ActualNativeMovingFunnelTrial l.group (V i) g c a
          (modelEnergy ((H₀).length (κ i))) ((H₀).length (κ i)) :=
  original_K17_full_cut_of_no_discard AC₀ K₀ W₀
    (markedBoundarySource J₀).slices (markedBoundaryCarrier AC₀ J₀ μ₀).bordered
    (markedBoundarySource J₀).native FunnelLongWaist.literalFunnelFamily
    (by unfold WP.Stable; omega) hg hs a c ha hc ht X hX

theorem joint_common_radius (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop) :
    Tendsto (fun g => edgeRadius g (cuspScale g (n g)) /
      Real.sqrt (Real.log g/cuspScale g (n g))) atTop (𝓝 1) ∧
    Tendsto (fun g => edgeGoodRadius g (cuspScale g (n g)) /
      Real.sqrt (Real.log g/cuspScale g (n g))) atTop (𝓝 1) :=
  original_K17_radius_sqrt_asymptotic n hc hclog

theorem joint_discard_limit
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop)
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun g => ∫⁻ X : (G₀).Moduli g (n g) (fun _ => 0),
      ((pantsEnergyCount (H₀) X (1/4-a*(cuspScale g (n g))^2) -
        originalMovingGoodThresholdCount (AC₀) (K₀) W₀ n a a g X : ℕ) : ℝ≥0∞)
      ∂wpProbability (G₀) g (n g)) atTop (𝓝 0) :=
  wp_moving_original_good_threshold_discard AC₀ K₀ R₀ μ₀ n W₀ hc hclog a ha

end WP.V5.Stage1.LiteralCutTransplant
