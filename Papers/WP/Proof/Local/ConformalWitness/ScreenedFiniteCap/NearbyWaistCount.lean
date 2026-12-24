import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeScreenCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistClassWindow
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CompactBallDeck
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.BallCountFactor
import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.ScreenTV
import Papers.WP.Proof.Local.InvariantLaw.QuotientLaw
import Papers.WP.Proof.Local.Targets.LocalFamilyTargets

/-! The X.1 denominator count: actual simple waists in a fixed physical
length and root-distance box, before imposing any finite-side condition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set MeasureTheory Metric
open scoped NNReal ENNReal Topology UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.AxisIntersection WP.V5.Local.BallBorel WP.V5.Local.Factorial
open WP.V5.Local.SamplingCounting WP.V5.Stage1
open WP.V5.Local.WordGraphBorel WP.V5.Local.WindowGroup WP.V5.Local.Statements
open WP.V5.MeasuredGeometry WP.External.HyperbolicPacking

/-- A primitive representative has its own physical lifted axis meeting
the closed root ball. Conjugacy classes are counted only once below. -/
def nearbySimpleWaist (R d L : ℝ) (Γ : SurfaceGroup) (a : PSL2) : Prop :=
  IsPrimitiveIn Γ.val.group a ∧ IsAxial a ∧ hasSimpleWaistTrace Γ a ∧
    pslWaistLength a ∈ Icc d L ∧ ∃ x ∈ closedBall UpperHalfPlane.I R, x ∈ axisSet a

theorem measurableSet_nearbySimpleWaist (R d L : ℝ) :
    MeasurableSet {q : SurfaceGroup × PSL2 | nearbySimpleWaist R d L q.1 q.2} := by
  have hAxis : IsClosed {a : PSL2 | ∃ x ∈ closedBall UpperHalfPlane.I R, x ∈ axisSet a} :=
    isClosed_exists_mem_compact _ isClosed_axisSet_graph _ (isCompact_closedBall _ _)
  exact measurableSet_primitiveRelation.inter
    ((measurableSet_isAxial.preimage measurable_snd).inter
      (measurableSet_hasSimpleWaistTrace.inter
        (((measurable_pslWaistLength.comp measurable_snd) measurableSet_Icc).inter
          (hAxis.measurableSet.preimage measurable_snd))))

private theorem nearbySimpleWaist_window {R d L : ℝ} {Γ : SurfaceGroup} {a : PSL2}
    (h : nearbySimpleWaist R d L Γ a) : displacement a ≤ 2 * R + L := by
  obtain ⟨_, ⟨f, hf, P, hP, hF⟩, _, hL, x, hx, hAx⟩ := h
  rw [axisSet_eq_range a f hf P hP hF] at hAx
  obtain ⟨t, rfl⟩ := hAx
  have hLen := (pslWaistLength_eq_period a f hf P hP hF).symm.trans_le hL.2
  have hMove : dist (f t) (a • f t) = P := by
    rw [hF, hf.dist_eq, Real.dist_eq, show t - (t + P) = -P by ring, abs_neg, abs_of_pos hP]
  have hNear : dist UpperHalfPlane.I (f t) ≤ R := by simpa only [mem_closedBall, dist_comm] using hx
  have hBack : dist (a • f t) (a • UpperHalfPlane.I) ≤ R := by
    rw [(isometry_smul ℍ a).dist_eq, dist_comm]
    exact hNear
  have h₁ := dist_triangle UpperHalfPlane.I (f t) (a • UpperHalfPlane.I)
  have h₂ := dist_triangle (f t) (a • f t) (a • UpperHalfPlane.I)
  change dist UpperHalfPlane.I (a • UpperHalfPlane.I) ≤ 2 * R + L
  linarith only [hLen, hMove, hNear, hBack, h₁, h₂]

/-- Draw witnesses from the actual unoriented waist classes in the box. -/
def hasAtLeastNearbySimpleWaists (R d L : ℝ) (Γ : SurfaceGroup) (k : ℕ) : Prop :=
  ∃ a : Fin k → PSL2, (∀ i, nearbySimpleWaist R d L Γ (a i)) ∧
    Pairwise fun i j => ¬cuspConjugate Γ (a i) (a j)

def nearbySimpleWaistCount (R d L : ℝ) (Γ : SurfaceGroup) : ℕ :=
  sSup {k | hasAtLeastNearbySimpleWaists R d L Γ k}

private theorem hasAtLeastNearbySimpleWaists_bound (R d L : ℝ) (Γ : SurfaceGroup) (k : ℕ)
    (h : hasAtLeastNearbySimpleWaists R d L Γ k) :
    k ≤ (primitiveWindow Γ.val.group (2 * R + L)).ncard := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  obtain ⟨a, ha, hDistinct⟩ := h
  let U := primitiveWindow Γ.val.group (2 * R + L)
  let hf : U.Finite := finite_primitiveWindow Γ.val.group (2 * R + L)
  let f : Fin k → U := fun i => ⟨a i, (ha i).1, nearbySimpleWaist_window (ha i)⟩
  have hInj : Function.Injective f := by
    intro i j he
    by_contra hn
    have hEqual : a j = a i := (congrArg Subtype.val he).symm
    exact hDistinct hn ⟨1, Γ.val.group.one_mem, Or.inl (by simpa only [one_mul, inv_one, mul_one] using hEqual)⟩
  let : Finite U := hf.to_subtype
  have h := Nat.card_le_card_of_injective f hInj
  simpa only [Nat.card_fin, Nat.card_coe_set_eq] using h

theorem le_nearbySimpleWaistCount_iff (R d L : ℝ) (Γ : SurfaceGroup) (k : ℕ) :
    k ≤ nearbySimpleWaistCount R d L Γ ↔ hasAtLeastNearbySimpleWaists R d L Γ k := by
  let S := {n | hasAtLeastNearbySimpleWaists R d L Γ n}
  have hB : BddAbove S := ⟨_, fun n hn => hasAtLeastNearbySimpleWaists_bound R d L Γ n hn⟩
  have hN : S.Nonempty := ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  change k ≤ sSup S ↔ k ∈ S
  constructor
  · intro h
    obtain ⟨a, ha, hPair⟩ := Nat.sSup_mem hN hB
    let e := Fin.castLE h
    exact ⟨a ∘ e, fun i => ha (e i), fun _ _ hne => hPair (fun he => hne (Fin.castLE_injective h he))⟩
  · exact fun h => le_csSup hB h

theorem measurable_nearbySimpleWaistCount (R d L : ℝ) :
    Measurable (nearbySimpleWaistCount R d L) := by
  apply measurable_to_countable'
  intro k
  have hAtLeast (j : ℕ) : MeasurableSet {Γ : SurfaceGroup |
      hasAtLeastNearbySimpleWaists R d L Γ j} :=
    measurableSet_pairwise_waist_witnesses (nearbySimpleWaist R d L)
      (measurableSet_nearbySimpleWaist R d L) (fun _ _ h => h.1.1) j
  have hEq : {Γ : SurfaceGroup | nearbySimpleWaistCount R d L Γ = k} =
      {Γ : SurfaceGroup | hasAtLeastNearbySimpleWaists R d L Γ k} \
        {Γ : SurfaceGroup | hasAtLeastNearbySimpleWaists R d L Γ (k + 1)} := by
    ext Γ
    simp only [mem_ofPred_eq, mem_sdiff, ← le_nearbySimpleWaistCount_iff]
    omega
  change MeasurableSet {Γ : SurfaceGroup | nearbySimpleWaistCount R d L Γ = k}
  rw [hEq]
  exact (hAtLeast k).diff (hAtLeast (k + 1))

theorem nearbySimpleWaistCount_bound (R d L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) :
    ∃ M : ℕ, ∀ Γ : SurfaceGroup, nearbySimpleWaistCount R d L Γ ≤ M := by
  obtain ⟨M, hM⟩ := rootedPrimitiveBoundTarget.1 (2 * R + L) (by positivity)
  refine ⟨M, fun Γ => ?_⟩
  exact (hasAtLeastNearbySimpleWaists_bound R d L Γ _
      ((le_nearbySimpleWaistCount_iff R d L Γ _).mp le_rfl)).trans
    (hM Γ.val.group Γ.property.1 Γ.property.2).2

/-- Short positive roots and nonperiodic crossings of the actual waist
are all detected in the same full window. -/
theorem nearbySimpleWaist_iff_fullWindow {R d L : ℝ} (Γ : SurfaceGroup) (n : ℕ)
    (hL : 0 ≤ L) (hn : 2 * (R + L) ≤ n) (a : PSL2) :
    nearbySimpleWaist R d L Γ a ↔
      nearbySimpleWaist R d L (fullWindowSurface Γ n) a := by
  let K := fullWindowSurface Γ n
  have hK : K.val.group ≤ Γ.val.group := fullWindowSurface_le Γ n
  have hW := fullWindowSurface_window_eq Γ n
  have hShort (g : PSL2) (hg : g ∈ Γ.val.group) (hD : displacement g ≤ n) :
      g ∈ K.val.group := mem_fullWindowSurface_of_short Γ n g hg hD
  have hN (H : SurfaceGroup) (h : nearbySimpleWaist R d L H a) : displacement a ≤ n :=
    (nearbySimpleWaist_window h).trans (by linarith only [hn, hL])
  have hS (haΓ : a ∈ Γ.val.group) (haK : a ∈ K.val.group)
      (hAx : IsAxial a) (hL : pslWaistLength a ≤ L)
      (hNear : ∃ x ∈ closedBall UpperHalfPlane.I R, x ∈ axisSet a) :
      hasSimpleWaistTrace Γ a ↔ hasSimpleWaistTrace K a := by
    obtain ⟨f, hf, P, hP, hF⟩ := hAx
    obtain ⟨x, hx, hxA⟩ := hNear
    rw [axisSet_eq_range a f hf P hP hF] at hxA
    obtain ⟨t, rfl⟩ := hxA
    have hP' : P ≤ L := (pslWaistLength_eq_period a f hf P hP hF).symm.trans_le hL
    exact hasSimpleWaistTrace_agrees_of_fullWindow n hW.symm a haΓ haK f hf P hP hF R t
      (by simpa only [mem_closedBall, dist_comm] using hx) (by linarith only [hP', hn])
  constructor
  · intro h
    have haK := hShort a h.1.1 (hN Γ h)
    refine ⟨⟨haK, h.1.2.1, fun b hb m hm => h.1.2.2 b (hK hb) m hm⟩,
      h.2.1, (hS h.1.1 haK h.2.1 h.2.2.2.1.2 h.2.2.2.2).mp h.2.2.1, h.2.2.2⟩
  · intro h
    have haΓ := hK h.1.1
    refine ⟨⟨haΓ, h.1.2.1, ?_⟩, h.2.1,
      (hS haΓ h.1.1 h.2.1 h.2.2.2.1.2 h.2.2.2.2).mpr h.2.2.1, h.2.2.2⟩
    intro b hb m hm he
    have hD := point_displacement_le_positive_power Γ.val.group Γ.property.2 b hb m
      (by omega) UpperHalfPlane.I
    change displacement b ≤ displacement (b ^ m) at hD
    rw [he] at hD
    exact h.1.2.2 b (hShort b hb (hD.trans (hN K h))) m hm he

theorem nearbySimpleWaistCount_eq_fullWindow {R d L : ℝ} (Γ : SurfaceGroup) (n : ℕ)
    (hL : 0 ≤ L) (hn : 2 * (R + L) ≤ n) :
    nearbySimpleWaistCount R d L Γ = nearbySimpleWaistCount R d L (fullWindowSurface Γ n) := by
  let K := fullWindowSurface Γ n
  have hK := fullWindowSurface_le Γ n
  have hP (a : PSL2) := nearbySimpleWaist_iff_fullWindow (R := R) (d := d) Γ n hL hn a
  apply congrArg sSup
  ext k
  constructor
  · rintro ⟨a, ha, hd⟩
    refine ⟨a, fun i => (hP (a i)).mp (ha i), fun i j hij he => hd hij ?_⟩
    obtain ⟨u, hu, huEq⟩ := he
    exact ⟨u, hK hu, huEq⟩
  · rintro ⟨a, ha, hd⟩
    refine ⟨a, fun i => (hP (a i)).mpr (ha i), fun i j hij he => hd hij ?_⟩
    have hi := (hP (a i)).mpr (ha i)
    have hj := (hP (a j)).mpr (ha j)
    obtain ⟨f, hf, P, hP₀, hF⟩ := hi.2.1
    obtain ⟨x, hx, hxA⟩ := hi.2.2.2.2
    obtain ⟨y, hy, hyA⟩ := hj.2.2.2.2
    have hLen := (pslWaistLength_eq_period _ f hf P hP₀ hF).symm.trans_le hi.2.2.2.1.2
    exact (waist_cuspConjugate_agrees_of_fullWindow Γ K hK n (fullWindowSurface_window_eq Γ n)
      (a i) (a j) hi.1.1 hi.2.2.1 f hf P hP₀ hF R R x y hxA hyA
      (by simpa only [mem_closedBall, dist_comm] using hx)
      (by simpa only [mem_closedBall, dist_comm] using hy) (by linarith only [hn, hL, hLen])).mpr he

private theorem nearbySimpleWaist_of_isometricDeckEquiv
    {R d L : ℝ} {Γ Δ : SurfaceGroup} {E : DeckIsometry}
    (h : IsometricDeckConjugacy Γ Δ E) (hI : E UpperHalfPlane.I = UpperHalfPlane.I)
    (a : Deck Γ) (ha : nearbySimpleWaist R d L Γ a.val) :
    nearbySimpleWaist R d L Δ (isometricDeckEquiv Γ Δ E h a : PSL2) := by
  obtain ⟨hPrim, hAx, hS, hL, x, hx, hxA⟩ := ha
  refine ⟨(primitive_isometricDeckEquiv_iff h a).mpr hPrim,
    (axial_isometricDeckEquiv_iff h a).mpr hAx, (simple_isometricDeckEquiv_iff h a hAx).mpr hS,
    ?_, E x, ?_, ?_⟩
  · simpa only [pslWaistLength_isometricDeckEquiv h a hAx] using hL
  · rw [mem_closedBall, ← hI, E.dist_eq]
    exact hx
  · rw [axisSet_isometricDeckEquiv h a hAx]
    exact mem_image_of_mem E hxA

private theorem hasAtLeastNearbySimpleWaists_of_isometricDeckEquiv
    {R d L : ℝ} {Γ Δ : SurfaceGroup} {E : DeckIsometry}
    (h : IsometricDeckConjugacy Γ Δ E) (hI : E UpperHalfPlane.I = UpperHalfPlane.I)
    (j : ℕ) (hj : hasAtLeastNearbySimpleWaists R d L Γ j) :
    hasAtLeastNearbySimpleWaists R d L Δ j := by
  obtain ⟨a, ha, hd⟩ := hj
  let A (i : Fin j) : Deck Γ := ⟨a i, (ha i).1.1⟩
  refine ⟨fun i => (isometricDeckEquiv Γ Δ E h (A i) : PSL2),
    fun i => nearbySimpleWaist_of_isometricDeckEquiv h hI (A i) (ha i), ?_⟩
  intro i l hil he
  exact hd hil ((cuspConjugate_isometricDeckEquiv_iff h (A i) (A l)).mp he)

theorem nearbySimpleWaistCount_eq_of_full_pointed_conjugacy
    (R d L : ℝ) {Γ Δ : SurfaceGroup} {E : DeckIsometry}
    (h : IsometricDeckConjugacy Γ Δ E) (hI : E UpperHalfPlane.I = UpperHalfPlane.I) :
    nearbySimpleWaistCount R d L Γ = nearbySimpleWaistCount R d L Δ := by
  have hI' : E.symm UpperHalfPlane.I = UpperHalfPlane.I := by
    apply E.injective
    rw [E.apply_symm_apply, hI]
  apply congrArg sSup
  ext j
  exact ⟨hasAtLeastNearbySimpleWaists_of_isometricDeckEquiv h hI j,
    hasAtLeastNearbySimpleWaists_of_isometricDeckEquiv (isometricDeckConjugacy_symm h) hI' j⟩

/-- The exact unscreened nearby simple-waist count is a bounded Borel
observable of the original pointed measured ball. -/
theorem nearbySimpleWaistCount_has_Borel_ball_observable (C : QuotientClassicalGeometry)
    (R d L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (r : ℝ≥0)
    (hr : (r : ℝ) = R + L + 1) :
    ∃ (M : ℕ) (N : CompactGHP → ℕ), Measurable N ∧ (∀ x, N x ≤ M) ∧
      ∀ Γ, N (quotientBall C Γ r) = nearbySimpleWaistCount R d L Γ := by
  obtain ⟨M, hM⟩ := nearbySimpleWaistCount_bound R d L hR hL
  refine ⟨M, boundedCount_factors_through_quotientBall C r M _
    (measurable_nearbySimpleWaistCount R d L) hM ?_⟩
  intro Γ Δ hQ
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let : DiscreteTopology (Deck Δ) := Δ.property.1
  let lΓ := CoherentLift.classicalLift Γ.val.group Γ.property.2
  let lΔ := CoherentLift.classicalLift Δ.val.group Δ.property.2
  let n : ℕ := ⌈2 * (R + L)⌉₊
  have hBudget : 2 * (R + L) ≤ (n : ℝ) := Nat.le_ceil _
  have hn : (n : ℝ) < 2 * (r : ℝ) := by
    have h := Nat.ceil_lt_add_one (a := (2 * (R + L) : ℝ)) (by positivity)
    linarith only [h, hr]
  obtain ⟨E, hE, hConj⟩ := compact_quotientBall_recognizes_fullWindow C Γ Δ lΓ lΔ r
    (by linarith only [hr, hR, hL]) n hn hQ
  calc
    _ = nearbySimpleWaistCount R d L (fullWindowSurface Γ n) :=
      nearbySimpleWaistCount_eq_fullWindow Γ n hL hBudget
    _ = nearbySimpleWaistCount R d L (fullWindowSurface Δ n) :=
      nearbySimpleWaistCount_eq_of_full_pointed_conjugacy R d L hConj hE
    _ = _ := (nearbySimpleWaistCount_eq_fullWindow Δ n hL hBudget).symm

open Filter WP.V5.Local.AreaRootedBalls WP.V5.Local.InvariantLaw
open WP.V5.Local.SurfaceRooting WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.Local.Joint WP.External

universe v w

/-- The denominator of the X.1 finite-side comparison passes under the
actual (20.1) law. Its expectation uses the same original framed WP draw
as the quotient ball and the same limiting IRS. -/
theorem actual_wp_nearby_waist_count_mean_tendsto
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
    (B : SourceBundle A hc) (C : QuotientClassicalGeometry)
    (lam : ℝ) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hA : AnnealedAt B C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ k, WP.Stable (gs k) (ns k))
    (hpos : ∀ k, G.wpMeasure (gs k) (ns k) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun k => cuspDensity (gs k) (ns k)) atTop (𝓝 lam))
    (R d L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) :
    Tendsto (fun k => ∫⁻ Γ, (nearbySimpleWaistCount R d L Γ : ℝ≥0∞)
        ∂(surfaceRootedWPLaw B (gs k) (ns k) (hs k)))
      atTop (𝓝 (∫⁻ Γ, (nearbySimpleWaistCount R d L Γ : ℝ≥0∞) ∂η)) := by
  let r : ℝ≥0 := ⟨R + L + 1, by positivity⟩
  obtain ⟨M, N, hN, hM, hEq⟩ :=
    nearbySimpleWaistCount_has_Borel_ball_observable C R d L hR hL r rfl
  let ν (k : ℕ) := surfaceRootedWPLaw B (gs k) (ns k) (hs k)
  let (k : ℕ) : IsProbabilityMeasure (ν k) :=
    surfaceRootedWPLaw_isProbability B (gs k) (ns k) (hs k) (hpos k)
  let Q (Γ : SurfaceGroup) := quotientBall C Γ r
  let : IsFiniteMeasure (η.map Q) := Measure.isFiniteMeasure_map η Q
  let (k : ℕ) : IsFiniteMeasure ((ν k).map Q) := Measure.isFiniteMeasure_map (ν k) Q
  have hTV := hA.2 gs ns hs hpos hg hd r
  simp only [wpBallLaw_eq_rooted_surface_pushforward, unframedQuotientLaw_ballLaw] at hTV
  have h := bounded_count_mean_tendsto_of_totalVariation N hN M hM
    (η.map Q) (fun k => (ν k).map Q) hTV
  have hN' : Measurable (fun b => (N b : ℝ≥0∞)) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp hN
  simpa only [lintegral_map hN' (measurable_quotientBall C r), Q, hEq] using h

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
