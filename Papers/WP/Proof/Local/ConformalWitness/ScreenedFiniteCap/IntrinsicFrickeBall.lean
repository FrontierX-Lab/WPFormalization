import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeRootCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeWindowCorrespondence

/-! The exact isometry-saturated X.1 rooted cap count descends to
the original pointed measured ball with the printed radius. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
open Set MeasureTheory Metric Filter
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Local.Statements
open WP.V5.Local.WindowGroup WP.V5.Local.BallBorel WP.V5.Local.SamplingCounting
open WP.V5.Stage1 WP.V5.MeasuredGeometry WP.External.HyperbolicPacking

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))

private theorem intrinsicSide_iff_screen_form (k : ℕ) (d L t : ℝ) (p : WaistSideRoot) :
    intrinsicFrickeScreenedSide S Z σ k d L t p ↔
      capSideScreen (groupInIntrinsicFrickeScreen S Z σ) k d L t p :=
  ⟨fun ⟨⟨hp,hs,hSep,hL,hC,hA,hT⟩,hF⟩ => ⟨hp,hs,hSep,hL,hC,hA,hF,hT⟩,
    fun ⟨hp,hs,hSep,hL,hC,hA,hF,hT⟩ => ⟨⟨hp,hs,hSep,hL,hC,hA,hT⟩,hF⟩⟩

private theorem intrinsic_count_screen_form (k : ℕ) (d L t B : ℝ) (Γ : SurfaceGroup) :
    intrinsicRootFrickeWaistCount S Z σ k d L t B Γ =
      rootedCapScreenCount (groupInIntrinsicFrickeScreen S Z σ) k d L t B Γ := by
  have hAt (a : PSL2) : intrinsicRootFrickeWaist S Z σ k d L t B Γ a ↔
      rootedCapScreenWaist (groupInIntrinsicFrickeScreen S Z σ) k d L t B Γ a :=
    ⟨fun ⟨hD,p,he,hS⟩ => ⟨hD,p,he,(intrinsicSide_iff_screen_form S Z σ k d L t p).mp hS⟩,
      fun ⟨hD,p,he,hS⟩ => ⟨hD,p,he,(intrinsicSide_iff_screen_form S Z σ k d L t p).mpr hS⟩⟩
  apply congrArg sSup
  ext j
  constructor
  · rintro ⟨a,ha,hPair⟩
    exact ⟨a,fun i => (hAt (a i)).mp (ha i),hPair⟩
  · rintro ⟨a,ha,hPair⟩
    exact ⟨a,fun i => (hAt (a i)).mpr (ha i),hPair⟩

theorem intrinsic_rooted_fricke_count_eq_short_window
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (k : ℕ) (d L t D : ℝ)
    (ht : 0 ≤ t) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hBound : FrickeScreenRetainedBound S Z σ k d L t D) :
    intrinsicRootFrickeWaistCount S Z σ k d L t (2*D+L) Γ =
      intrinsicRootFrickeWaistCount S Z σ k d L t (2*D+L)
        (fullWindowSurface Γ (retainedCapWindow D L)) := by
  have hb : CapScreenRetainedBound (groupInIntrinsicFrickeScreen S Z σ) k d L t D :=
    fun p hp => intrinsicFrickeScreenedSide_retained_bound S Z σ k d L t D hBound p
      ((intrinsicSide_iff_screen_form S Z σ k d L t p).mpr hp)
  rw [intrinsic_count_screen_form,intrinsic_count_screen_form]
  exact rooted_cap_screen_count_eq_short_window _ Γ l k d L t D ht hD hL hb

private theorem intrinsicRootFrickeWaist_of_pointed_isometry
    (k : ℕ) (d L t B : ℝ)
    {Γ Δ : SurfaceGroup} {E : DeckIsometry} (h : IsometricDeckConjugacy Γ Δ E)
    (hI : E UpperHalfPlane.I = UpperHalfPlane.I)
    (l : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ)) (a : Deck Γ)
    (hA : intrinsicRootFrickeWaist S Z σ k d L t B Γ (a : PSL2)) :
    intrinsicRootFrickeWaist S Z σ k d L t B Δ (isometricDeckEquiv Γ Δ E h a : PSL2) := by
  obtain ⟨hD,⟨v,hv⟩,he,hP⟩ := hA
  change v = ((Γ,(a : PSL2)),UpperHalfPlane.I) at he
  subst v
  let p : WaistSideRoot := ⟨((Γ,(a : PSL2)),UpperHalfPlane.I),hv⟩
  let q := isometricWaistSideRoot p Δ E h
  have hMove := dist_isometricDeckEquiv h a UpperHalfPlane.I
  rw [hI] at hMove
  refine ⟨?_,q,?_,(intrinsicFrickeScreenedSide_isometric_iff S Z σ k d L t p Δ E h l lΔ).mpr hP⟩
  · change dist UpperHalfPlane.I ((isometricDeckEquiv Γ Δ E h a : PSL2) • UpperHalfPlane.I) ≤ B
    rwa [hMove]
  · change ((Δ,(isometricDeckEquiv Γ Δ E h a : PSL2)),E UpperHalfPlane.I) = _
    rw [hI]

theorem intrinsicRootFrickeWaistCount_eq_of_full_pointed_conjugacy
    (k : ℕ) (d L t B : ℝ)
    {Γ Δ : SurfaceGroup} {E : DeckIsometry} (h : IsometricDeckConjugacy Γ Δ E)
    (hI : E UpperHalfPlane.I = UpperHalfPlane.I)
    (l : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ)) :
    intrinsicRootFrickeWaistCount S Z σ k d L t B Γ =
      intrinsicRootFrickeWaistCount S Z σ k d L t B Δ := by
  have transfer {G H : SurfaceGroup} {e : DeckIsometry}
      (hG : IsometricDeckConjugacy G H e) (hI' : e UpperHalfPlane.I = UpperHalfPlane.I)
      (lG : SL2Lift (Deck G)) (lH : SL2Lift (Deck H)) (j : ℕ)
      (ha : hasAtLeastIntrinsicRootFrickeWaists S Z σ k d L t B G j) :
      hasAtLeastIntrinsicRootFrickeWaists S Z σ k d L t B H j := by
    obtain ⟨a,ha,hSep⟩ := ha
    have haG (i : Fin j) : a i ∈ G.val.group := by
      obtain ⟨_,p,hp,_⟩ := ha i
      have h := p.property.1
      rwa [hp] at h
    let A (i : Fin j) : Deck G := ⟨a i,haG i⟩
    refine ⟨fun i => (isometricDeckEquiv G H e hG (A i) : PSL2),
      fun i => intrinsicRootFrickeWaist_of_pointed_isometry S Z σ k d L t B
        hG hI' lG lH (A i) (ha i),fun i l hne he => hSep hne ?_⟩
    exact (cuspConjugate_isometricDeckEquiv_iff hG (A i) (A l)).mp he
  have hI' : E.symm UpperHalfPlane.I = UpperHalfPlane.I := by
    apply E.injective
    rw [E.apply_symm_apply,hI]
  apply congrArg sSup
  ext j
  exact ⟨transfer h hI l lΔ j,transfer (isometricDeckConjugacy_symm h) hI' lΔ l j⟩

private theorem uniform_intrinsicRootFrickeWaistCount_bound (B : ℝ) (hB : 0 ≤ B) :
    ∃ M : ℕ, ∀ (k : ℕ) (d L t : ℝ) (Γ : SurfaceGroup),
      intrinsicRootFrickeWaistCount S Z σ k d L t B Γ ≤ M := by
  obtain ⟨M,hM⟩ := rootedPrimitiveBoundTarget.1 B hB
  refine ⟨M,fun k d L t Γ=>?_⟩
  obtain ⟨hf,hcard⟩ := hM Γ.val.group Γ.property.1 Γ.property.2
  let j := intrinsicRootFrickeWaistCount S Z σ k d L t B Γ
  obtain ⟨a,ha,hSep⟩ := (le_intrinsicRootFrickeWaistCount_iff S Z σ k d L t B Γ j).mp le_rfl
  let f (i : Fin j) : ↥hf.toFinset :=
    ⟨a i,hf.mem_toFinset.mpr (by
      obtain ⟨hm,p,he,hGeom,_⟩ := ha i
      have hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2 := hGeom.1
      rw [he] at hp
      exact ⟨hp,hm⟩)⟩
  have hInj : Function.Injective f := by
    intro i l he
    by_contra hn
    have hEq : a i = a l := congrArg Subtype.val he
    exact hSep hn ⟨1,Γ.val.group.one_mem,Or.inl
      (by simpa only [one_mul,inv_one,mul_one] using hEq.symm)⟩
  have h := Fintype.card_le_of_injective f hInj
  simpa only [Fintype.card_fin,Fintype.card_coe,← Set.ncard_eq_toFinset_card _ hf] using h.trans
    (show Fintype.card ↥hf.toFinset ≤ M by
      simpa only [Fintype.card_coe,← Set.ncard_eq_toFinset_card _ hf] using hcard)

theorem intrinsic_rooted_fricke_count_has_Borel_ball_observable
    (C : QuotientClassicalGeometry)
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (k : ℕ) (d L t D : ℝ) (ht : 0 ≤ t) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hBound : FrickeScreenRetainedBound S Z σ k d L t D)
    (r : ℝ≥0) (hr : (r : ℝ) = D+L+2) :
    ∃ (M : ℕ) (F : CompactGHP → ℕ), Measurable F ∧ (∀ x, F x ≤ M) ∧
      ∀ Γ, F (quotientBall C Γ r) = intrinsicRootFrickeWaistCount S Z σ k d L t (2*D+L) Γ := by
  obtain ⟨M,hM⟩ := uniform_intrinsicRootFrickeWaistCount_bound S Z σ (2*D+L) (by positivity)
  refine ⟨M,boundedCount_factors_through_quotientBall C r M _
    (measurable_intrinsicRootFrickeWaistCount S Z σ k d L t (2*D+L) b hb hσ)
    (hM k d L t) ?_⟩
  intro Γ Δ hQ
  let N := retainedCapWindow D L
  let l := CoherentLift.classicalLift Γ.val.group Γ.property.2
  let lΔ := CoherentLift.classicalLift Δ.val.group Δ.property.2
  have hN : (N : ℝ) < 2*(r : ℝ) := by
    rw [hr]
    exact retainedCapWindow_lt_twice_radius D L hD hL
  obtain ⟨E,hE,hConj⟩ := compact_quotientBall_recognizes_fullWindow C Γ Δ l lΔ r
    (by linarith only [hr,hD,hL]) N hN hQ
  let l' := CoherentLift.restrictLift l (fullWindowSurface Γ N).val.group (fullWindowSurface_le Γ N)
  let lΔ' := CoherentLift.restrictLift lΔ (fullWindowSurface Δ N).val.group (fullWindowSurface_le Δ N)
  have hG := intrinsic_rooted_fricke_count_eq_short_window S Z σ Γ l k d L t D ht hD hL hBound
  have hH := intrinsic_rooted_fricke_count_eq_short_window S Z σ Δ lΔ k d L t D ht hD hL hBound
  exact hG.trans ((intrinsicRootFrickeWaistCount_eq_of_full_pointed_conjugacy S Z σ
    k d L t (2*D+L) hConj hE l' lΔ').trans hH.symm)


open WP.V5.Local.WPSource WP.V5.Local.AreaRootedBalls WP.V5.Local.InvariantLaw
open WP.V5.Local.SurfaceRooting WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.External

universe v w

/-- Both the exact intrinsic rooted count and its positivity event
transfer under the original WP ball law in (20.1). -/
theorem actual_wp_intrinsic_fricke_count_and_hit_tendsto_with_retained_bound
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {Hgeo : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization Hgeo}
    {hc : CompleteAmbient A}
    (B : SourceBundle A hc) {g n : ℕ} {hStable : WP.Stable g n}
    (reference : ClassicalWPTypeSource B g n hStable) (Y : Set (Fin n))
    (τ : Set (TotalModuli reference.referencePeripheral Y)) (C : QuotientClassicalGeometry)
    (hCompact : IsCompact τ) (hτ : MeasurableSet τ)
    (k : ℕ) (d L t : ℝ) (hd : 0 < d) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (lam : ℝ) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hA : AnnealedAt B C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ j, WP.Stable (gs j) (ns j))
    (hpos : ∀ j, G.wpMeasure (gs j) (ns j) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun j => cuspDensity (gs j) (ns j)) atTop (𝓝 lam)) :
    ∃ D : ℝ, 0 ≤ D ∧
      FrickeScreenRetainedBound reference.referencePeripheral Y τ k d L t D ∧
      let N := intrinsicRootFrickeWaistCount reference.referencePeripheral Y τ k d L t (2*D+L)
      let μ (j : ℕ) := surfaceRootedWPLaw B (gs j) (ns j) (hs j)
      Tendsto (fun j => ∫⁻ Γ, (N Γ : ℝ≥0∞) ∂μ j) atTop (𝓝 (∫⁻ Γ, (N Γ : ℝ≥0∞) ∂η)) ∧
      Tendsto (fun j => ((μ j) {Γ | 0 < N Γ}).toReal)
        atTop (𝓝 ((η {Γ | 0 < N Γ}).toReal)) := by
  obtain ⟨D,hD,hBound⟩ := compact_actual_fricke_screen_retained_bound reference Y τ
    hCompact k d L t hd ht
  obtain ⟨m,b,hb⟩ := exists_actual_fricke_reference_generators reference
  let r : ℝ≥0 := ⟨D+L+2,by positivity⟩
  obtain ⟨M,F,hF,hM,hBall⟩ := intrinsic_rooted_fricke_count_has_Borel_ball_observable
    reference.referencePeripheral Y τ C b hb hτ k d L t D ht hD hL hBound r rfl
  let ν (j : ℕ) := surfaceRootedWPLaw B (gs j) (ns j) (hs j)
  let (j : ℕ) : IsProbabilityMeasure (ν j) :=
    surfaceRootedWPLaw_isProbability B (gs j) (ns j) (hs j) (hpos j)
  let Q (Γ : SurfaceGroup) := quotientBall C Γ r
  let : IsFiniteMeasure (η.map Q) := Measure.isFiniteMeasure_map η Q
  let (j : ℕ) : IsFiniteMeasure ((ν j).map Q) := Measure.isFiniteMeasure_map (ν j) Q
  have hTV := hA.2 gs ns hs hpos hg hDensity r
  simp only [wpBallLaw_eq_rooted_surface_pushforward,unframedQuotientLaw_ballLaw] at hTV
  refine ⟨D,hD,hBound,?_ ,?_⟩
  · have h := WP.V5.Local.ConformalWitness.BadCapMultiplicity.bounded_count_mean_tendsto_of_totalVariation
      F hF M hM (η.map Q) (fun j => (ν j).map Q) hTV
    have hF' : Measurable (fun c => (F c : ℝ≥0∞)) :=
      (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp hF
    simpa only [lintegral_map hF' (measurable_quotientBall C r),Q,hBall] using h
  · let U := {c : CompactGHP | 0 < F c}
    have hU : MeasurableSet U := measurableSet_lt measurable_const hF
    have hLim : Tendsto (fun j => (((ν j).map Q) U).toReal) atTop (𝓝 (((η.map Q) U).toReal)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hTV ε hε] with j hj
      rw [Real.dist_eq]
      exact (event_le_totalVariationDistance ((ν j).map Q) (η.map Q) U hU).trans_lt
        (by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (totalVariationDistance_nonneg _ _)] using hj)
    have hEvent : Q ⁻¹' U =
        {Γ | 0 < intrinsicRootFrickeWaistCount reference.referencePeripheral Y τ k d L t (2*D+L) Γ} :=
      Set.ext fun Γ => by simp only [mem_preimage,U,mem_ofPred_eq,Q,hBall]
    simpa only [Measure.map_apply (measurable_quotientBall C r) hU,hEvent,Q,ν] using hLim

/-- The exact Borel count and positivity event of the actual kept cap
readout converge under the original rooted WP law. -/
theorem actual_wp_intrinsic_fricke_count_and_hit_tendsto
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {Hgeo : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization Hgeo}
    {hc : CompleteAmbient A}
    (B : SourceBundle A hc) {g n : ℕ} {hStable : WP.Stable g n}
    (reference : ClassicalWPTypeSource B g n hStable) (Y : Set (Fin n))
    (τ : Set (TotalModuli reference.referencePeripheral Y)) (C : QuotientClassicalGeometry)
    (hCompact : IsCompact τ) (hτ : MeasurableSet τ)
    (k : ℕ) (d L t : ℝ) (hd : 0 < d) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (lam : ℝ) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hA : AnnealedAt B C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ j, WP.Stable (gs j) (ns j))
    (hpos : ∀ j, G.wpMeasure (gs j) (ns j) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun j => cuspDensity (gs j) (ns j)) atTop (𝓝 lam)) :
    ∃ D : ℝ, 0 ≤ D ∧
      let N := intrinsicRootFrickeWaistCount reference.referencePeripheral Y τ k d L t (2*D+L)
      let μ (j : ℕ) := surfaceRootedWPLaw B (gs j) (ns j) (hs j)
      Tendsto (fun j => ∫⁻ Γ, (N Γ : ℝ≥0∞) ∂μ j) atTop (𝓝 (∫⁻ Γ, (N Γ : ℝ≥0∞) ∂η)) ∧
      Tendsto (fun j => ((μ j) {Γ | 0 < N Γ}).toReal)
        atTop (𝓝 ((η {Γ | 0 < N Γ}).toReal)) := by
  obtain ⟨D,hD,_,hLimits⟩ := actual_wp_intrinsic_fricke_count_and_hit_tendsto_with_retained_bound
    B reference Y τ C hCompact hτ k d L t hd hL ht lam η hA gs ns hs hpos hg hDensity
  exact ⟨D,hD,hLimits⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
