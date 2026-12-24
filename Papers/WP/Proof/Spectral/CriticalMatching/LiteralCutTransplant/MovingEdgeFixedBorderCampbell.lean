import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderBorel
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingMixedTupleDiscard

/-! Relative marked-witness loss in the original Campbell integral.
Normalization on a fixed-length fibre is removed before integrating
its physical old lengths and twists. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory Filter WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Critical.DisjointPants
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Representation WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.BasedCarrier WP.V5.Local.WordGraphBorel
open scoped Classical ENNReal BigOperators UpperHalfPlane MatrixGroups _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B0 : SourceBundle A AC.complete_domain}
  (W0 : ClassicalWPSource B0) (D : ClassicalBorderedSlices W0)
  {g n k : ℕ} (o : PantsStarOrbit T g n k) (hg : 2 ≤ g) (hn : 2*k ≤ n)
  (F : ClassicalFixedBorderPantsSource AC Cuts W0 D o hg hn)

/-- The marked tuple counted in the original length windows. -/
def markedPantsWindowTest (I : Fin k → Set ℝ) (p : FixedBorderPantsPoint o) : ℝ≥0∞ :=
  if ∀ i, H.length (p.2.val i) ∈ I i then 1 else 0

/-- The original marked rejection in the same windows. -/
def markedPantsRejectedWindowTest (I : Fin k → Set ℝ) (S R : ℝ)
    (l : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface))
    (p : FixedBorderPantsPoint o) : ℝ≥0∞ :=
  if (∀ i, H.length (p.2.val i) ∈ I i) ∧
      ∃ h : ∀ i, H.length (p.2.val i) ≤ S,
        let p₀ := fixedBorderOrderedTuple o p (by omega) S h
        ∃ i, ¬ originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) p.1 S (l p.1) R
          ⟨p₀.val.val i,p₀.val.property.2 i⟩ then 1 else 0

private theorem original_marked_loss_on_fixed_border_fibre
    (hk : 1 ≤ k) (I : Fin k → Set ℝ) (S R : ℝ) (hI : ∀ i, I i ⊆ Icc 0 S)
    (l : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface))
    (δ : ℝ≥0∞) (s : PositiveOldLengths k) (τ : MarkedTwists s)
    (hBound : ∀ hs : ∀ i, s.val i ≤ S,
      (markedComplementWP hn s) (fixedBorderBadPantsEvent AC Cuts W0 D o hg hn F s τ S R hs l) ≤ δ) :
    (∫⁻ Y, markedPantsRejectedWindowTest AC Cuts o hg I S R l (F.glue s τ Y)
      ∂G.wpMeasure g (n-k) (markedComplementLengths hn s)) ≤
    δ*(∫⁻ Y, markedPantsWindowTest o I (F.glue s τ Y)
      ∂G.wpMeasure g (n-k) (markedComplementLengths hn s)) := by
  let μ := G.wpMeasure g (n-k) (markedComplementLengths hn s)
  let m := μ univ
  let goodLength : Prop := ∀ i, s.val i ∈ I i
  have hL (Y : G.Moduli g (n-k) (markedComplementLengths hn s)) (i : Fin k) := (F.physical s τ Y).1 i
  have hWindow (Y : G.Moduli g (n-k) (markedComplementLengths hn s)) :
      (∀ i, H.length ((F.glue s τ Y).2.val i) ∈ I i) ↔ goodLength := by
    simp only [hL,goodLength]
  by_cases h : goodLength
  · have hs₀ (i : Fin k) := (hI i (h i)).2
    let bad := fixedBorderBadPantsEvent AC Cuts W0 D o hg hn F s τ S R hs₀ l
    have hBad (Y : G.Moduli g (n-k) (markedComplementLengths hn s)) :
        markedPantsRejectedWindowTest AC Cuts o hg I S R l (F.glue s τ Y) = bad.indicator 1 Y := by
      have hH : ∀ i, H.length ((F.glue s τ Y).2.val i) ≤ S := fun i => (hL Y i).trans_le (hs₀ i)
      have he : ((∀ i, H.length ((F.glue s τ Y).2.val i) ∈ I i) ∧ ∃ h : ∀ i, H.length ((F.glue s τ Y).2.val i) ≤ S,
          let p := F.glue s τ Y
          let p₀ := fixedBorderOrderedTuple o p (by omega) S h
          ∃ i, ¬originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) p.1 S (l p.1) R
            ⟨p₀.val.val i,p₀.val.property.2 i⟩) ↔ Y ∈ bad := by
        exact ⟨fun ⟨_,h'⟩ => h'.choose_spec,fun h' => ⟨(hWindow Y).mpr h,hH,h'⟩⟩
      unfold markedPantsRejectedWindowTest
      by_cases hb : Y ∈ bad
      · rw [ite_eq_left (he.mpr hb),indicator_of_mem hb]
        rfl
      · rw [ite_eq_right (fun hv => hb (he.mp hv)),indicator_of_notMem hb]
    have hAll (Y : G.Moduli g (n-k) (markedComplementLengths hn s)) :
        markedPantsWindowTest o I (F.glue s τ Y) = 1 := by
      exact ite_eq_left ((hWindow Y).mpr h)
    have hBound₀ := (lintegral_indicator_one_le (μ := markedComplementWP (G:=G) (g:=g) hn s) bad).trans (hBound hs₀)
    have hMeas := markedComplementWP_isProbabilityMeasure (G:=G) (g:=g) hg hn s hk
    have hMass : m⁻¹*m = 1 := by
      have he := hMeas.measure_univ
      simpa only [markedComplementWP,Measure.smul_apply,smul_eq_mul,m,μ] using he
    have hStable : Stable g (n-k) := by unfold Stable; omega
    have hNotTop : m ≠ ⊤ := G.finite_volume g (n-k) _ hStable
      (activeBoundaryLengths_nonneg _ _ (fun i => (s.property i).le))
    have hNZ : m ≠ 0 := by intro hz; rw [hz,mul_zero] at hMass; exact zero_ne_one hMass
    have hUndo : m*m⁻¹ = 1 := ENNReal.mul_inv_cancel hNZ hNotTop
    have hBound₁ : (∫⁻ Y, bad.indicator (1 : G.Moduli g (n-k) (markedComplementLengths hn s) → ℝ≥0∞) Y ∂μ) ≤ δ*m := by
      change (∫⁻ Y, bad.indicator _ Y ∂(m⁻¹ • μ)) ≤ δ at hBound₀
      rw [lintegral_smul_measure,smul_eq_mul] at hBound₀
      have he := mul_le_mul' (le_refl m) hBound₀
      rw [←mul_assoc,hUndo,one_mul,mul_comm m δ] at he
      exact he
    simp_rw [hBad,hAll]
    change (∫⁻ Y, bad.indicator _ Y ∂μ) ≤ δ*(∫⁻ _Y, (1:ℝ≥0∞) ∂μ)
    simpa only [lintegral_const,one_mul] using hBound₁
  · have hZero (Y : G.Moduli g (n-k) (markedComplementLengths hn s)) :
      markedPantsRejectedWindowTest AC Cuts o hg I S R l (F.glue s τ Y) = 0 := by
      exact ite_eq_right (fun hb => h ((hWindow Y).mp hb.1))
    simp_rw [hZero,lintegral_zero]
    exact bot_le

/-- Borel test conditions for the ordinary marked Campbell formula. These
are exactly the tests in `ClassicalFixedBorderPantsSource.campbell`. -/
def FixedBorderCampbellBorel (f : FixedBorderPantsPoint o → ℝ≥0∞) : Prop :=
  Measurable (f ∘ F.chartPoint) ∧
  Measurable (fun X : G.Moduli g n (fun _ => 0) =>
    ∑' κ : {κ : Fin k → H.Primitive g n X // T.orbitMem o.val X κ}, f ⟨X,κ⟩) ∧
  ∀ s τ, Measurable (fun Y => f (F.glue s τ Y))

/-- The exact relative marked loss in the original normalized WP
Campbell integral follows from the pointwise fixed positive-fibre bound.
The original ordered marked orbit and all original length windows stay fixed. -/
theorem original_marked_K12_relative_loss_of_fixed_fibre
    (hk : 1 ≤ k) (I : Fin k → Set ℝ) (S R : ℝ) (hI : ∀ i, I i ⊆ Icc 0 S)
    (l : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface))
    (δ : ℝ≥0∞) (hδ : δ ≠ ⊤)
    (hW : FixedBorderCampbellBorel AC Cuts W0 D o hg hn F (markedPantsWindowTest o I))
    (hR : FixedBorderCampbellBorel AC Cuts W0 D o hg hn F (markedPantsRejectedWindowTest AC Cuts o hg I S R l))
    (hBound : ∀ (s : PositiveOldLengths k) (τ : MarkedTwists s) (hs : ∀ i, s.val i ≤ S),
      (markedComplementWP hn s) (fixedBorderBadPantsEvent AC Cuts W0 D o hg hn F s τ S R hs l) ≤ δ) :
    (∫⁻ X : G.Moduli g n (fun _ => 0),
      ∑' κ : {κ : Fin k → H.Primitive g n X // T.orbitMem o.val X κ},
        markedPantsRejectedWindowTest AC Cuts o hg I S R l ⟨X,κ⟩ ∂wpProbability G g n) ≤
    δ*(∫⁻ X : G.Moduli g n (fun _ => 0),
      ∑' κ : {κ : Fin k → H.Primitive g n X // T.orbitMem o.val X κ},
        markedPantsWindowTest o I ⟨X,κ⟩ ∂wpProbability G g n) := by
  let f := markedPantsRejectedWindowTest AC Cuts o hg I S R l
  let g₀ := markedPantsWindowTest o I
  change (∫⁻ X, ∑' κ : {κ : Fin k → H.Primitive g n X // T.orbitMem o.val X κ}, f ⟨X,κ⟩ ∂wpProbability G g n) ≤
    δ*(∫⁻ X, ∑' κ : {κ : Fin k → H.Primitive g n X // T.orbitMem o.val X κ}, g₀ ⟨X,κ⟩ ∂wpProbability G g n)
  simp only [wpProbability,lintegral_smul_measure,smul_eq_mul]
  rw [←mul_assoc δ, mul_comm δ, mul_assoc]
  apply mul_le_mul' le_rfl
  rw [F.campbell f hR.1 hR.2.1 hR.2.2, F.campbell g₀ hW.1 hW.2.1 hW.2.2]
  rw [←lintegral_const_mul' δ _ hδ]
  apply lintegral_mono
  intro x
  by_cases hx : ∀ i, 0 < x i
  · simp only [dite_eq_left hx]
    let s : PositiveOldLengths k := ⟨x,hx⟩
    let temp (q : FixedBorderPantsPoint o → ℝ≥0∞) (τ : Fin k → ℝ) : ℝ≥0∞ :=
      if hτ : τ ∈ markedTwistBox s then
        ∫⁻ Y, q (F.glue s ⟨τ,hτ⟩ Y) ∂G.wpMeasure g (n-k) (markedComplementLengths hn s)
      else 0
    let J := ∏ i, ENNReal.ofReal (x i)
    change J*(∫⁻ τ, temp f τ ∂markedTwistProbability s) ≤
      δ*(J*(∫⁻ τ, temp g₀ τ ∂markedTwistProbability s))
    rw [←mul_assoc δ, mul_comm δ J, mul_assoc,←lintegral_const_mul' δ _ hδ]
    apply mul_le_mul' le_rfl
    apply lintegral_mono
    intro τ
    by_cases hτ : τ ∈ markedTwistBox s
    · simpa only [temp,dite_eq_left hτ] using original_marked_loss_on_fixed_border_fibre AC Cuts W0 D o hg hn F hk I S R hI
        l δ s ⟨τ,hτ⟩ (hBound s ⟨τ,hτ⟩)
    · simp only [temp,dite_eq_right hτ,mul_zero,le_refl]
  · simp only [dite_eq_right hx,mul_zero,le_refl]

/-- An independently ordinary Borel coordinate readout of each named
primitive cuff, with the original source group and original curve class. -/
def MarkedCuffBorelReadout {E : Type*} [MeasurableSpace E]
    (p : E → FixedBorderPantsPoint o)
    (l : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface)) : Prop :=
  let st : Stable g n := by unfold Stable; omega
  ∀ i : Fin k, ∃ a : E → PSL2,
    Measurable (fun e => (B0.group g n st (p e).1,a e)) ∧
    ∀ e, let x := p e
      ∃ ha : IsPrimitiveIn (B0.group g n st x.1).val.group (a e) ∧ IsAxial (a e),
        originalCurveOfNative AC st x.1 B0 (l x.1) ⟨a e,ha⟩ = x.2.val i

/-- The actual cutoffs and rejection observables are Borel from the
ordinary readout of the same labelled old geodesics. -/
theorem marked_pants_window_tests_measurable {E : Type*} [MeasurableSpace E]
    (p : E → FixedBorderPantsPoint o)
    (I : Fin k → Set ℝ) (S R : ℝ) (hI : ∀ i, MeasurableSet (I i)) (hIS : ∀ i, I i ⊆ Icc 0 S)
    (l : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface))
    (hRead : MarkedCuffBorelReadout AC (B0:=B0) o hg p l) :
    Measurable (markedPantsWindowTest o I ∘ p) ∧
    Measurable (markedPantsRejectedWindowTest AC Cuts o hg I S R l ∘ p) := by
  let st : Stable g n := by unfold Stable; omega
  unfold MarkedCuffBorelReadout at hRead
  dsimp only at hRead
  choose a hMeas hRead using hRead
  let window : Set E := {e | ∀ i, H.length ((p e).2.val i) ∈ I i}
  have hLen (i : Fin k) : Measurable (fun e => H.length ((p e).2.val i)) := by
    have hE : (fun e => H.length ((p e).2.val i)) = fun e => pslWaistLength (a i e) := by
      funext e
      obtain ⟨ha,hγ⟩ := hRead i e
      have h := originalCurveOfNative_length AC st (p e).1 B0 (l (p e).1) ⟨a i e,ha⟩
      rw [hγ] at h
      exact h
    rw [hE]
    exact measurable_pslWaistLength.comp (hMeas i).snd
  have hWindow : MeasurableSet window := by
    have hE : window = ⋂ i, (fun e => H.length ((p e).2.val i)) ⁻¹' I i := by
      ext e
      simp [window]
    rw [hE]
    exact MeasurableSet.iInter (fun i => (hI i).preimage (hLen i))
  have hW : (markedPantsWindowTest o I ∘ p) = window.indicator 1 := by
    funext e
    by_cases he : e ∈ window
    · exact (ite_eq_left he).trans (indicator_of_mem he (1:E→ℝ≥0∞)).symm
    · exact (ite_eq_right he).trans (indicator_of_notMem he (1:E→ℝ≥0∞)).symm
  refine ⟨?_,?_⟩
  · rw [hW]
    exact measurable_const.indicator hWindow
  · let read (i : Fin k) (e : E) := (B0.group g n st (p e).1,a i e)
    let bad := window ∩ ⋃ i : Fin k, (read i ⁻¹' nativeGoodPantsEvent S R univ)ᶜ
    have hB : MeasurableSet bad := hWindow.inter (MeasurableSet.iUnion fun i =>
      ((hMeas i) (measurableSet_nativeGoodPantsEvent S R univ MeasurableSet.univ)).compl)
    have hE : markedPantsRejectedWindowTest AC Cuts o hg I S R l ∘ p = bad.indicator 1 := by
      funext e
      by_cases he : e ∈ window
      · let x := p e
        let hLength (i : Fin k) : H.length (x.2.val i) ≤ S := (hIS i (he i)).2
        let p₀ := fixedBorderOrderedTuple o x (by omega) S hLength
        have hGood (i : Fin k) : originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) x.1 S (l x.1) R
            ⟨p₀.val.val i,p₀.val.property.2 i⟩ ↔ read i e ∈ nativeGoodPantsEvent S R univ := by
          obtain ⟨ha,hCurve⟩ := hRead i e
          have hEq := nativeGoodPantsEvent_iff_original AC Cuts st (by omega) x.1 B0 (l x.1) S R univ (a i e)
          constructor
          · intro hG
            apply hEq.mpr
            refine ⟨ha,?_⟩
            rw [hCurve]
            exact (mem_originalMovingGoodBin AC Cuts (by omega) x.1 S (l x.1) R univ (p₀.val.val i)).mpr
              ⟨mem_univ _,p₀.val.property.2 i,hG⟩
          · intro hG
            obtain ⟨ha',hNative⟩ := hEq.mp hG
            have hw : originalCurveOfNative AC st x.1 B0 (l x.1) ⟨a i e,ha'⟩ = p₀.val.val i := hCurve
            rw [hw] at hNative
            exact ((mem_originalMovingGoodBin AC Cuts (by omega) x.1 S (l x.1) R univ _).mp hNative).2.2
        have hA : ((∀ i, H.length (x.2.val i) ∈ I i) ∧
            ∃ h : ∀ i, H.length (x.2.val i) ≤ S,
              let p₁ := fixedBorderOrderedTuple o x (by omega) S h
              ∃ i, ¬originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) x.1 S (l x.1) R
                ⟨p₁.val.val i,p₁.val.property.2 i⟩) ↔ e ∈ bad := by
          simp only [bad,mem_inter_iff,mem_iUnion,mem_compl_iff,mem_preimage,he,true_and]
          constructor
          · rintro ⟨_,h,i,hi⟩
            exact ⟨i,fun hNative => hi ((hGood i).mpr hNative)⟩
          · rintro ⟨i,hi⟩
            exact ⟨he,hLength,i,fun hOriginal => hi ((hGood i).mp hOriginal)⟩
        simp only [Function.comp_apply,markedPantsRejectedWindowTest]
        by_cases hb : e ∈ bad
        · rw [ite_eq_left (hA.mpr hb),indicator_of_mem hb]
          rfl
        · rw [ite_eq_right (fun h => hb (hA.mp h)),indicator_of_notMem hb]
      · simp only [Function.comp_apply,markedPantsRejectedWindowTest]
        rw [ite_eq_right (fun h => he h.1),indicator_of_notMem (fun h => he h.1)]
    rw [hE]
    exact measurable_const.indicator hB

/-- Summing the marked rejected observable over the original labelled
star orbits counts exactly the rejected original physical tuples. -/
theorem original_marked_rejected_sum_eq_card (hk : 1 ≤ k)
    (X : G.Moduli g n (fun _ => 0)) (S R : ℝ) (I : Fin k → Set ℝ) (hIS : ∀ i, I i ⊆ Icc 0 S)
    (l : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface)) :
    let Wide := {p : OrderedTuple T (r:=k) X S // ∀ j, H.length (p.val.val j) ∈ I j}
    (∑ o : PantsStarOrbit T g n k, ∑' κ : {κ : Fin k → H.Primitive g n X // T.orbitMem o.val X κ},
      markedPantsRejectedWindowTest AC Cuts o hg I S R l ⟨X,κ⟩) =
    (Nat.card {p : Wide // ∃ i, ¬originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) X S (l X) R
      ⟨p.val.val.val i,p.val.val.property.2 i⟩} : ℝ≥0∞) := by
  dsimp only
  let Small (o : PantsStarOrbit T g n k) := {κ : Fin k → H.Primitive g n X // T.orbitMem o.val X κ}
  let inside (o : PantsStarOrbit T g n k) (κ : Small o) : Prop := ∀ i, H.length (κ.val i) ≤ S
  let f (o : PantsStarOrbit T g n k) (κ : Small o) := markedPantsRejectedWindowTest AC Cuts o hg I S R l ⟨X,κ⟩
  let Gt (p : OrderedTuple T (r:=k) X S) : Prop := ∀ j, H.length (p.val.val j) ∈ I j
  let Bad (p : OrderedTuple T (r:=k) X S) : Prop := ∃ i,
    ¬originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) X S (l X) R
      ⟨p.val.val i,p.val.property.2 i⟩
  let GoodCut := {p : OrderedTuple T (r:=k) X S | Gt p ∧ Bad p}
  have hLoc (o : PantsStarOrbit T g n k) : (∑' κ : Small o, f o κ) =
      ∑' κ : {κ : Small o // inside o κ}, f o κ.val := by
    let K : Set (Small o) := {κ | inside o κ}
    change _ = ∑' κ : K, f o κ.val
    rw [tsum_subtype K]
    apply tsum_congr
    intro κ
    by_cases hin : κ ∈ K
    · exact (indicator_of_mem hin _).symm
    · rw [indicator_of_notMem hin]
      exact ite_eq_right (fun hh => hin (fun i => (hIS i (hh.1 i)).2))
  let hRe (o : PantsStarOrbit T g n k) : {κ : Small o // inside o κ} ≃
      {κ : Fin k → H.Primitive g n X // T.orbitMem o.val X κ ∧ ∀ i, H.length (κ i) ≤ S} :=
    Equiv.subtypeSubtypeEquivSubtypeInter (fun κ => T.orbitMem o.val X κ) (fun κ => ∀ i, H.length (κ i) ≤ S)
  have hEq (o : PantsStarOrbit T g n k) : (∑' κ : Small o, f o κ) =
      ∑' κ : {κ : Fin k → H.Primitive g n X // T.orbitMem o.val X κ ∧ ∀ i, H.length (κ i) ≤ S},
        f o ⟨κ.val,κ.property.1⟩ := by
    rw [hLoc]
    let F (κ : {κ : Fin k → H.Primitive g n X // T.orbitMem o.val X κ ∧ ∀ i, H.length (κ i) ≤ S}) :=
      f o ⟨κ.val,κ.property.1⟩
    calc
      _ = ∑' κ : {κ : Small o // inside o κ}, F (hRe o κ) := by
        apply tsum_congr
        intro κ
        congr 1
      _ = _ := (hRe o).tsum_eq F
  change (∑ o : PantsStarOrbit T g n k, ∑' κ : Small o, f o κ) = _
  have hSum : (∑ o : PantsStarOrbit T g n k, ∑' κ : Small o, f o κ) =
      ∑' p : PantsStarShortTuple T (r:=k) X S, f p.1 ⟨p.2.val,p.2.property.1⟩ := by
    unfold PantsStarShortTuple
    rw [ENNReal.tsum_sigma',tsum_fintype]
    exact Finset.sum_congr rfl (fun o _ => hEq o)
  rw [hSum]
  let applyCut := starTupleEquiv T (r:=k) (by omega : 1 ≤ g) hk X S
  have hMove : (∑' p : PantsStarShortTuple T (r:=k) X S,
      f p.1 ⟨p.2.val,p.2.property.1⟩) = ∑' y, GoodCut.indicator (fun _ => (1:ℝ≥0∞)) y := by
    calc
      _ = ∑' p : PantsStarShortTuple T (r:=k) X S,
          GoodCut.indicator (fun _ => (1:ℝ≥0∞)) (applyCut p) := by
        apply tsum_congr
        intro p
        let y := applyCut p
        have hShort : ∀ i, H.length (p.2.val i) ≤ S := p.2.property.2
        have hE : ((∀ i, H.length (p.2.val i) ∈ I i) ∧
            ∃ h : ∀ i, H.length (p.2.val i) ≤ S,
              let p₀ := fixedBorderOrderedTuple p.1 (⟨X,⟨p.2.val,p.2.property.1⟩⟩ : FixedBorderPantsPoint p.1)
                (by omega) S h
              ∃ i, ¬originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) X S (l X) R
                ⟨p₀.val.val i,p₀.val.property.2 i⟩) ↔ y ∈ GoodCut := by
          exact ⟨fun ⟨hy,h⟩ => ⟨hy,h.choose_spec⟩,fun ⟨hy,h⟩ => ⟨hy,hShort,h⟩⟩
        by_cases hy : y ∈ GoodCut
        · rw [indicator_of_mem hy]
          exact ite_eq_left (hE.mpr hy)
        · rw [indicator_of_notMem hy]
          exact ite_eq_right (fun h => hy (hE.mp h))
      _ = _ := applyCut.tsum_eq (GoodCut.indicator _)
  change (∑' p : PantsStarShortTuple T (r:=k) X S, f p.1 ⟨p.2.val,p.2.property.1⟩) = _
  rw [hMove,←tsum_subtype GoodCut (fun _ => (1:ℝ≥0∞)),tsum_fintype,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one,←Nat.card_eq_fintype_card]
  exact_mod_cast (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter Gt Bad)).symm

/-- Exact expected loss for the original WP counts in (K.12), summed over
all labelled star orbits. The Borel inputs are the ordinary same-chart
native cuff readout and the Borel counting map of the marked cover. -/
theorem original_wp_marked_K12_relative_loss
    (hk : 1 ≤ k) (I : Fin k → Set ℝ) (S R : ℝ) (hI : ∀ i, MeasurableSet (I i)) (hIS : ∀ i, I i ⊆ Icc 0 S)
    (l : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface))
    (Fs : ∀ o : PantsStarOrbit T g n k, ClassicalFixedBorderPantsSource AC Cuts W0 D o hg hn)
    (hChart : ∀ o, MarkedCuffBorelReadout AC (B0:=B0) o hg (Fs o).chartPoint l)
    (hFibre : ∀ o (s : PositiveOldLengths k) (τ : MarkedTwists s),
      MarkedCuffBorelReadout AC (B0:=B0) o hg ((Fs o).glue s τ) l)
    (hFold : ∀ o (f : FixedBorderPantsPoint o → ℝ≥0∞), Measurable (f ∘ (Fs o).chartPoint) →
      Measurable (fun X : G.Moduli g n (fun _ => 0) =>
        ∑' κ : {κ : Fin k → H.Primitive g n X // T.orbitMem o.val X κ}, f ⟨X,κ⟩))
    (δ : ℝ≥0∞) (hδ : δ ≠ ⊤)
    (hBound : ∀ (o : PantsStarOrbit T g n k) (s : PositiveOldLengths k) (τ : MarkedTwists s) (hs : ∀ i, s.val i ≤ S),
      (markedComplementWP hn s) (fixedBorderBadPantsEvent AC Cuts W0 D o hg hn (Fs o) s τ S R hs l) ≤ δ) :
    (∫⁻ X : G.Moduli g n (fun _ => 0),
      (Nat.card {p : {p : OrderedTuple T (r:=k) X S // ∀ j, H.length (p.val.val j) ∈ I j} //
        ∃ i, ¬originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) X S (l X) R
          ⟨p.val.val.val i,p.val.val.property.2 i⟩} : ℝ≥0∞) ∂wpProbability G g n) ≤
    δ*(∫⁻ X, (windowCount T X S I : ℝ≥0∞) ∂wpProbability G g n) := by
  let f (o : PantsStarOrbit T g n k) := markedPantsRejectedWindowTest AC Cuts o hg I S R l
  let g₀ (o : PantsStarOrbit T g n k) := markedPantsWindowTest o I
  let lift (o : PantsStarOrbit T g n k) (q : FixedBorderPantsPoint o → ℝ≥0∞)
      (X : G.Moduli g n (fun _ => 0)) :=
    ∑' κ : {κ : Fin k → H.Primitive g n X // T.orbitMem o.val X κ}, q ⟨X,κ⟩
  have hChart₀ (o : PantsStarOrbit T g n k) :=
    marked_pants_window_tests_measurable AC Cuts o hg (Fs o).chartPoint I S R hI hIS l (hChart o)
  have hF (o : PantsStarOrbit T g n k) : FixedBorderCampbellBorel AC Cuts W0 D o hg hn (Fs o) (f o) :=
    ⟨(hChart₀ o).2,hFold o (f o) (hChart₀ o).2,fun s τ =>
      (marked_pants_window_tests_measurable AC Cuts o hg ((Fs o).glue s τ) I S R hI hIS l (hFibre o s τ)).2⟩
  have hG (o : PantsStarOrbit T g n k) : FixedBorderCampbellBorel AC Cuts W0 D o hg hn (Fs o) (g₀ o) :=
    ⟨(hChart₀ o).1,hFold o (g₀ o) (hChart₀ o).1,fun s τ =>
      (marked_pants_window_tests_measurable AC Cuts o hg ((Fs o).glue s τ) I S R hI hIS l (hFibre o s τ)).1⟩
  have hWindow (X : G.Moduli g n (fun _ => 0)) :
      (∑ o : PantsStarOrbit T g n k, lift o (g₀ o) X) = (windowCount T X S I : ℝ≥0∞) := by
    have he (o : PantsStarOrbit T g n k) : lift o (g₀ o) X = T.orbitSum o.val (pantsWindowTest I) X := rfl
    simp_rw [he]
    exact (tsum_fintype (f := fun o : PantsStarOrbit T g n k => T.orbitSum o.val (pantsWindowTest I) X)).symm.trans
      (orbitSum_eq_count T (by omega) hk X S I hIS)
  calc
    _ = (∫⁻ X, ∑ o : PantsStarOrbit T g n k, lift o (f o) X ∂wpProbability G g n) :=
      lintegral_congr (fun X => (original_marked_rejected_sum_eq_card AC Cuts hg hk X S R I hIS l).symm)
    _ ≤ δ*(∫⁻ X, ∑ o : PantsStarOrbit T g n k, lift o (g₀ o) X ∂wpProbability G g n) := by
      rw [lintegral_finsetSum _ (fun o _ => (hF o).2.1),lintegral_finsetSum _ (fun o _ => (hG o).2.1),Finset.mul_sum]
      apply Finset.sum_le_sum
      intro o _
      exact original_marked_K12_relative_loss_of_fixed_fibre AC Cuts W0 D o hg hn (Fs o) hk I S R hIS l δ hδ
        (hG o) (hF o) (hBound o)
    _ = _ := congrArg (δ * ·) (lintegral_congr hWindow)


omit g n k in
/-- The original expected loss with the quantitative (K.11) factor from
(K.12), uniformly for all old labelled windows and fixed positive fibres. -/
theorem wp_original_marked_K12_relative_error
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ,
      (∀ᶠ g in atTop, 2*k ≤ n g ∧ ((n g-k:ℕ):ℝ) ≤ Real.sqrt g) →
      ∀ᶠ g in atTop, ∀ (hg : 2 ≤ g) (hn : 2*k ≤ n g) (I : Fin k → Set ℝ) (S R : ℝ),
        0 ≤ S → 0 ≤ R → (∀ i, MeasurableSet (I i)) → (∀ i, I i ⊆ Icc 0 S) →
        ∀ (l : ∀ X : G.Moduli g (n g) (fun _ => 0), SL2Lift (sourceDeck (A.model g (n g) X).surface))
          (Fs : ∀ o : PantsStarOrbit T g (n g) k, ClassicalFixedBorderPantsSource AC Cuts W0 D o hg hn),
        (∀ o, MarkedCuffBorelReadout AC (B0:=B0) o hg (Fs o).chartPoint l) →
        (∀ o (s : PositiveOldLengths k) (τ : MarkedTwists s),
          MarkedCuffBorelReadout AC (B0:=B0) o hg ((Fs o).glue s τ) l) →
        (∀ o (f : FixedBorderPantsPoint o → ℝ≥0∞), Measurable (f ∘ (Fs o).chartPoint) →
          Measurable (fun X : G.Moduli g (n g) (fun _ => 0) =>
            ∑' κ : {κ : Fin k → H.Primitive g (n g) X // T.orbitMem o.val X κ}, f ⟨X,κ⟩)) →
        (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
          (Nat.card {p : {p : OrderedTuple T (r:=k) X S // ∀ j, H.length (p.val.val j) ∈ I j} //
            ∃ i, ¬originalMovingPantsGood AC Cuts (Nat.le_trans (by decide : 1 ≤ 2) hg) X S (l X) R
              ⟨p.val.val.val i,p.val.val.property.2 i⟩} : ℝ≥0∞) ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (C*Real.exp (C*(S+R+1))*(1+S+R)^C*(g:ℝ)^(-1/2:ℝ)) *
          ∫⁻ X, (windowCount T X S I : ℝ≥0∞) ∂wpProbability G g (n g) := by
  obtain ⟨C,hC,hK⟩ := wp_fixed_positive_border_K11 AC Cuts W0 D RG MI k hk
  refine ⟨C,hC,fun n hN => ?_⟩
  filter_upwards [hK n hN] with g hKg
  intro hg hn I S R hS hR hI hIS l Fs hChart hFibre hFold
  exact original_wp_marked_K12_relative_loss AC Cuts W0 D hg hn hk I S R hI hIS l Fs hChart hFibre hFold
    _ ENNReal.ofReal_ne_top (fun o s τ hs => hKg hg hn o (Fs o) s τ S R hS hR hs l)

omit k in
/-- For a singleton marking, the rejected physical tuple cardinality in
the exact expected loss is the original `Z - Zgood` of (K.12). -/
theorem original_singleton_K12_rejected_card
    (X : G.Moduli g n (fun _ => 0)) (S R : ℝ) (hR : 0 ≤ R) (I : Set ℝ)
    (l : SL2Lift (sourceDeck (A.model g n X).surface)) :
    let J := fun _ : Fin 1 => I
    let C := originalMovingGoodBin AC Cuts (Nat.le_trans (by decide : 1 ≤ 2) hg) X S l R I
    windowCount T X S J - C.card =
      Nat.card {p : {p : OrderedTuple T (r:=1) X S // ∀ j, H.length (p.val.val j) ∈ J j} //
        ∃ i, ¬originalMovingPantsGood AC Cuts (Nat.le_trans (by decide : 1 ≤ 2) hg) X S l R
          ⟨p.val.val.val i,p.val.val.property.2 i⟩} := by
  let J (_ : Fin 1) := I
  let α (_ : Fin 1) := 1
  let C := originalMovingGoodBin AC Cuts (Nat.le_trans (by decide : 1 ≤ 2) hg) X S l R I
  have hDis : Pairwise (fun i j : Fin 1 => Disjoint (J i) (J j)) :=
    fun _ _ h => (h (Subsingleton.elim _ _)).elim
  have hCard := moving_edge_original_good_mixed_loss_eq_rejected_tuple_card AC Cuts (Nat.le_trans (by decide : 1 ≤ 2) hg) X
    l S R hR J hDis α
  simp only [Fin.prod_univ_one,α,Nat.descFactorial_one] at hCard
  have hN : Fintype.card (Σ i : Fin 1, Fin (α i)) = 1 := by simp [α,Fintype.card_sigma]
  have hC {r : ℕ} (h : r = 1) :
      windowCount T (r:=r) X S (fun _ => I) - C.card =
        Nat.card {p : {p : OrderedTuple T (r:=r) X S // ∀ j, H.length (p.val.val j) ∈ I} //
          ¬∀ i,p.val.val.val i ∈ C} := by
    cases h
    exact hCard
  let Wide := {p : OrderedTuple T (r:=1) X S // ∀ j, H.length (p.val.val j) ∈ J j}
  have hEquiv (p : Wide) : (¬∀ i,p.val.val.val i ∈ C) ↔
      ∃ i, ¬originalMovingPantsGood AC Cuts (Nat.le_trans (by decide : 1 ≤ 2) hg) X S l R
        ⟨p.val.val.val i,p.val.val.property.2 i⟩ := by
    rw [not_forall]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨i,fun hGood => hi ?_⟩
      exact (mem_originalMovingGoodBin AC Cuts (Nat.le_trans (by decide : 1 ≤ 2) hg) X S l R I _).mpr
        ⟨p.property i,p.val.val.property.2 i,hGood⟩
    · rintro ⟨i,hi⟩
      refine ⟨i,fun hMem => hi ?_⟩
      exact ((mem_originalMovingGoodBin AC Cuts (Nat.le_trans (by decide : 1 ≤ 2) hg) X S l R I _).mp hMem).2.2
  exact (hC hN).trans (Nat.card_congr ((Equiv.refl Wide).subtypeEquiv hEquiv))

end WP.V5.Stage1.LiteralCutTransplant
