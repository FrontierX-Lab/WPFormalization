import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapRetainedLeafMean
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSharpWindowErrors
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNativeSyncEvents
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels

/-! The original fixed-cuff retained-leaf bound yields a vanishing bad
event on the original WP probability space at the Q.2 pruning window. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators Topology

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.Critical WP.RandomGeometry WP.RandomGeometry.PlanarCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.CoreSL WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.GenuineChildCut WP.V5.Local.CutSlot
open WP.V5.ActualCutFibres WP.V5.Stage1.PositivePlanar
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.LogCuspBudget
open WP.V5.Stage1.PruningRetainedStarComparison WP.V5.Stage1.PruningRetainedGoodEvent
open WP.V5.Stage1.NestedPlanarOrbits
open WP.V5.RawFibre
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs WP.V5.DenseGeometry WP.V5.DenseScales
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A AC.complete_domain} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G} (N : ClassicalBorderedWPSource W M)

/-- Apply a bound to the sum of physical retained attachment conductances
 times the squared root energy-dual norm of each original leaf branch. -/
def RetainedLeafWeightBound (W₀ : ClassicalWPSource SB) {g n : ℕ} (d b τ : ℝ)
    (X : G.Moduli g n (fun _ => 0)) (bounds : ℝ≥0∞ → Prop) : Prop :=
  ∀ {r : ℕ} (o : T.Orbit g n r) (κ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X κ),
    let B := A.model g n X
    let hc := AC.complete_domain g n X
    let l := chosenAmbientWPLift W₀ g n X
    letI : DiscreteTopology l.group := source_lift_discrete B.surface l
    letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
    let D := T.cut o
    let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
    ∀ (p : Fin D.components → ℍ) (_ : ∀ c, p c ∈ cutOpen l.group F)
      (_ : ∀ c, sourceImage B hc l F (p c) =
        ((Cuts.cut o X κ ho).piece c).point '' intrinsicInterior ((Cuts.cut o X κ ho).piece c).model)
      (U : Fin r → Finset (Fin D.components))
      (_ : ∀ i, D.IsSide i (U i)) (_ : ∀ i, D.SideGenus (U i) 0)
      (root : Fin D.components) (_ : ∀ i, root ∉ U i)
      (_ : ∀ i, 2 * (D.cuspSet (U i)).card < 2*g+n)
      (_ : ∀ i, H.length (κ i) ≤ d),
    let mass (j : Fin r) := nativeSideMass A T AC o X κ l p (U j) (actualTrimmedAmbient l.group F b)
    let E := retainedSourceEdges A T AC o X κ l p U (actualTrimmedAmbient l.group F b) b τ
    let c (e : Fin r) := conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
    bounds (∑ i ∈ E, ENNReal.ofReal (c i) * ∑ j ∈ D.internalEdges (U i),
      ENNReal.ofReal ((mass j / mass i)^2 * (c j)⁻¹))

include MI in
/-- At the paper's persistence window, the amplified physical leaf term is
below any fixed positive tolerance outside an original WP event of vanishing
probability. The original short-waist type agreement is supplied on that event. -/
theorem original_retained_leaf_fixed_cuff_pruning_probability
    (I : ∀ (a k : ℕ) (st : Stable 0 (a+k+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a := a) (l := k) (N.slices.typeSource 0 (a+k+1) st))
    (hCap : ClosedPlanarBoundaryCapping) (C : CollarGeometry G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n) (a θ : ℝ) (ha : 0 < a) (hθ : 0 < θ) :
    let L (g : ℕ) := Real.log ((n g : ℝ) + 2)
    let d (g : ℕ) := qPruningLength (n g)
    let b (g : ℕ) := (Real.sqrt (L g))⁻¹
    let τ (g : ℕ) := L g ^ 2 / denseS P g (n g)
    let amp (g : ℕ) := 400 * (1 + d g / (b g * (a * (denseEpsilon g (n g) ^ 2 / L g ^ 4))))
    ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      Tendsto (fun g => wpProbability G g (n g) (Bad g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∀ X ∉ Bad g,
        RetainedLeafWeightBound A T AC Cuts W (d g) (b g) (τ g) X
          (fun w => ENNReal.ofReal (amp g) * w < ENNReal.ofReal θ) := by
  classical
  dsimp only
  let L (g : ℕ) := Real.log ((n g : ℝ) + 2)
  let d (g : ℕ) := qPruningLength (n g)
  let b (g : ℕ) := (Real.sqrt (L g))⁻¹
  let τ (g : ℕ) := L g ^ 2 / denseS P g (n g)
  let amp (g : ℕ) := 400 * (1 + d g / (b g * (a * (denseEpsilon g (n g) ^ 2 / L g ^ 4))))
  obtain ⟨K, hK, hLeaf⟩ := original_retained_leaf_fixed_cuff_mean_le_uniform A T AC Cuts MI N I hCap
  obtain ⟨D, hD, hScale⟩ := dense_attachment_moment_scales_le P n hn
  obtain ⟨_, _, _, _, hs⟩ := dense_retained_pair_scale_bounds P n hn
  obtain ⟨B, hB, hBLimit, hAgree⟩ := q_native_short_cap_types_high_probability A T AC Cuts W N.slices C MI n hn
    (persistence_subcubic P n hn hw) 4 (by norm_num)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ (2 : ℝ)
      (tendsto_natCast_atTop_atTop.comp (WP.V5.DenseShifts.dense_cusps_tendsto n hn)))
  have hSmallB : ∀ᶠ g in atTop, b g ≤ Real.pi / 6 :=
    ((Real.tendsto_sqrt_atTop.comp hL).inv_tendsto_atTop.eventually_lt_const (by positivity)).mono
      (fun _ h => h.le)
  let Good (g : ℕ) (Q : G.Moduli g (n g) (fun _ => 0) → ℝ≥0∞) :=
    Measurable Q ∧
    (∫⁻ X, Q X ∂wpProbability G g (n g)) ≤
      ENNReal.ofReal (K * D * ((L g)⁻¹ * (L g ^ 2) ^ 3 * Real.sqrt (denseEta g (n g)))) ∧
    ∀ X ∉ B g, RetainedLeafWeightBound A T AC Cuts W (d g) (b g) (τ g) X (fun w => w ≤ Q X)
  have hGood : ∀ᶠ g in atTop, ∃ Q, Good g Q := by
    filter_upwards [hLeaf n hn, hScale, hs, hAgree, hL.eventually_ge_atTop (1 : ℝ),
      hSmallB, eventually_pruning_trim_bounds n hn, eventually_ge_atTop (3 : ℕ)] with
      g hLeafG hScaleG hS hAgreeG hL₁ hBπ hTrim hg
    let st : Stable g (n g) := by unfold Stable; omega
    let β := sourceCuspEquivAtWPLift W g (n g) st
    have hd : 0 ≤ d g := inv_nonneg.mpr (zero_le_one.trans hL₁)
    have hd₁ : d g ≤ 1 := inv_le_one_of_one_le₀ hL₁
    have hτ : 0 ≤ τ g := div_nonneg (sq_nonneg _) hS.2.2.1.le
    obtain ⟨Q, hQ, hMean, hDom⟩ := hLeafG (d g) (τ g) hd hd₁ hτ β st (sourceCuspEquiv_labels W g (n g) st)
    refine ⟨Q, hQ, hMean.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
    · have hScl := hScaleG (L g ^ 2) (d g) (sq_nonneg _) hd
      dsimp only at hScl
      have hτCubed : 0 ≤ τ g ^ (3 : ℕ) := pow_nonneg hτ 3
      have hSecond : 0 ≤ τ g ^ 3 * denseEpsilon g (n g) ^ (-(2 : ℝ)) :=
        mul_nonneg hτCubed (Real.rpow_nonneg hS.1.le _)
      have hThird : 0 ≤ τ g ^ 3 / (n g : ℝ) * denseEpsilon g (n g) ^ (-(7 / 2) : ℝ) :=
        mul_nonneg (div_nonneg hτCubed (Nat.cast_nonneg _)) (Real.rpow_nonneg hS.1.le _)
      change d g * ((n g : ℝ) * τ g ^ 3 * denseEpsilon g (n g) ^ (-(3 / 2) : ℝ) + _ + _) ≤ _ at hScl
      calc
        _ = K * (d g * ((n g : ℝ) * τ g ^ 3 * denseEpsilon g (n g) ^ (-(3 / 2) : ℝ))) := by ring
        _ ≤ K * (D * d g * (L g ^ 2) ^ 3 * Real.sqrt (denseEta g (n g))) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (add_nonneg hSecond hThird)) hd).trans (by
              simpa only [add_assoc] using hScl)) hK.le
        _ = _ := by
          change _ = K * D * (d g * (L g ^ 2) ^ 3 * Real.sqrt (denseEta g (n g)))
          ring
    · intro X hX r o κ ho
      dsimp only
      intro p hp hY U hside hgen root hroot hSmall hLen
      exact hDom X (hAgreeG st X hX) o κ ho p hp hY U hside hgen root hroot hSmall
        (b g) hTrim.1 hTrim.2.1 hBπ hTrim.2.2.2.1 hLen
  let Q (g : ℕ) : G.Moduli g (n g) (fun _ => 0) → ℝ≥0∞ :=
    if h : ∃ F, Good g F then h.choose else fun _ => 0
  have hQM (g : ℕ) : Measurable (Q g) := by
    unfold Q
    split_ifs with h
    · exact h.choose_spec.1
    · exact measurable_const
  have hQ : ∀ᶠ g in atTop, Good g (Q g) := hGood.mono fun g h => by
    simpa only [Q, dite_eq_left h] using h.choose_spec
  let BadQ (g : ℕ) := {X | ENNReal.ofReal θ ≤ ENNReal.ofReal (amp g) * Q g X}
  have hBadQ (g : ℕ) : MeasurableSet (BadQ g) :=
    measurableSet_le measurable_const (measurable_const.mul (hQM g))
  have hQlim : Tendsto (fun g => wpProbability G g (n g) (BadQ g)) atTop (𝓝 0) :=
    persistence_attachment_envelope_tail_tendsto_zero G n hn hw a (K * D) θ ha
      (mul_nonneg hK.le hD.le) hθ Q hQM (hQ.mono fun _ h => h.2.1)
  refine ⟨fun g => B g ∪ BadQ g, fun g => (hB g).union (hBadQ g), ?_, ?_⟩
  · have hUnion := hBLimit.add hQlim
    rw [add_zero] at hUnion
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUnion
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun _ => measure_union_le _ _)
  · filter_upwards [hQ] with g hg
    intro X hX
    have hXB : X ∉ B g := fun h => hX (Or.inl h)
    have hXQ : ENNReal.ofReal (amp g) * Q g X < ENNReal.ofReal θ :=
      lt_of_not_ge fun h => hX (Or.inr h)
    intro r o κ ho
    dsimp only
    intro p hp hY U hside hgen root hroot hSmall hLen
    exact (mul_le_mul' le_rfl (hg.2.2 X hXB o κ ho p hp hY U hside hgen root hroot hSmall hLen)).trans_lt hXQ

end WP.V5.Stage1.PruningAttachment
