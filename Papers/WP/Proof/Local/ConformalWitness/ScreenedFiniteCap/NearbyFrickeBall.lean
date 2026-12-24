import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NearbyFrickeCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NearbyFrickeWindow

/-! The (X.1) nearby-waist count factors through the original physical
pointed ball at distance R₁+D+L+2, with its sharp near-waist cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Metric MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel WP.V5.Local.Joint
open WP.V5.Local.BallBorel WP.V5.Local.Statements WP.V5.Stage1
open WP.V5.MeasuredGeometry
open WP.External.HyperbolicPacking

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))

theorem nearby_fricke_count_eq_fullWindow
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (k : ℕ) (d L t R₁ D ε : ℝ) (hD : 0 ≤ D) (hL : 0 < L)
    (ht : 0 ≤ t) (hε : ε ≤ 1/4)
    (hWidth : ε ≤ Real.arsinh (1/Real.sinh (L/2)))
    (hBound : FrickeScreenRetainedBound S Z σ k d L t D) :
    nearbyFrickeWaistCount S Z σ k d L t R₁ ε Γ =
      nearbyFrickeWaistCount S Z σ k d L t R₁ ε
        (fullWindowSurface Γ (retainedCapWindow (R₁+D) L)) := by
  let N := retainedCapWindow (R₁+D) L
  let K := fullWindowSurface Γ N
  let T (G : SurfaceGroup) (a : PSL2) := nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε G a
  have hNear (a : PSL2) : T Γ a ↔ T K a :=
    ⟨nearby_fricke_screened_waist_reconstructs S Z σ Γ l k d L t R₁ D ε hD hL ht hε hWidth hBound a,
      nearby_fricke_screened_waist_extends S Z σ Γ l k d L t R₁ D ε hD hL ht hε hWidth hBound a⟩
  have hClass (a b : PSL2) (ha : T Γ a) (hb : T Γ b) :
      cuspConjugate K a b ↔ cuspConjugate Γ a b := by
    obtain ⟨hp,⟨f,hf,P,hP,hF⟩,hs,hLen,x,hx,hxA⟩ :=
      nearbySimpleWaist_of_frickeScreenedProbe S Z σ k d L t R₁ ε Γ a ha
    obtain ⟨_,_,_,_,y,hy,hyA⟩ :=
      nearbySimpleWaist_of_frickeScreenedProbe S Z σ k d L t R₁ ε Γ b hb
    have hPL := (pslWaistLength_eq_period a f hf P hP hF).symm.trans_le hLen.2
    have hN := le_retainedCapWindow (R₁+D) L
    exact waist_cuspConjugate_agrees_of_fullWindow Γ K (fullWindowSurface_le Γ N)
      N (fullWindowSurface_window_eq Γ N) a b hp.1 hs f hf P hP hF R₁ R₁
      x y hxA hyA (by simpa only [mem_closedBall,dist_comm] using hx)
      (by simpa only [mem_closedBall,dist_comm] using hy)
      (by change _ ≤ (N : ℝ) at hN; linarith only [hN,hPL,hD,hL])
  apply congrArg sSup
  ext j
  constructor
  · rintro ⟨a,ha,hSep⟩
    exact ⟨a,fun i => (hNear (a i)).mp (ha i),fun i l hil he =>
      hSep hil ((hClass (a i) (a l) (ha i) (ha l)).mp he)⟩
  · rintro ⟨a,ha,hSep⟩
    have hActual (i : Fin j) : T Γ (a i) := (hNear (a i)).mpr (ha i)
    exact ⟨a,hActual,fun i l hil he =>
      hSep hil ((hClass (a i) (a l) (hActual i) (hActual l)).mpr he)⟩

/-- The exact nearby count is a bounded Borel observable of the actual
pointed metric and area ball, with the printed radius. -/
theorem nearby_fricke_count_has_Borel_ball_observable
    (C : QuotientClassicalGeometry)
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (hIntrinsic : FrickeScreenIntrinsic S Z σ)
    (k : ℕ) (d L t R₁ D ε : ℝ) (hR : 0 ≤ R₁) (hD : 0 ≤ D) (hL : 0 < L)
    (ht : 0 ≤ t) (hε : ε ≤ 1/4) (hLog : ε ≤ Real.log 2)
    (hWidth : ε ≤ Real.arsinh (1/Real.sinh (L/2)))
    (hBound : FrickeScreenRetainedBound S Z σ k d L t D)
    (r : ℝ≥0) (hr : (r : ℝ) = R₁+D+L+2) :
    ∃ (M : ℕ) (F : CompactGHP → ℕ), Measurable F ∧ (∀ x, F x ≤ M) ∧
      ∀ Γ, F (quotientBall C Γ r) = nearbyFrickeWaistCount S Z σ k d L t R₁ ε Γ := by
  obtain ⟨M,hM⟩ := nearbySimpleWaistCount_bound R₁ d L hR hL.le
  have hB (Γ : SurfaceGroup) : nearbyFrickeWaistCount S Z σ k d L t R₁ ε Γ ≤ M :=
    (nearbyFrickeWaistCount_le_nearbySimpleWaistCount S Z σ k d L t R₁ ε Γ).trans (hM Γ)
  refine ⟨M,boundedCount_factors_through_quotientBall C r M _
    (measurable_nearbyFrickeWaistCount S Z σ k d L t R₁ ε b hb hσ ht hLog) hB ?_⟩
  intro Γ Δ hQ
  let lΓ := CoherentLift.classicalLift Γ.val.group Γ.property.2
  let lΔ := CoherentLift.classicalLift Δ.val.group Δ.property.2
  let N := retainedCapWindow (R₁+D) L
  have hRad : 0 < (r : ℝ) := by linarith only [hr,hR,hD,hL]
  have hN : (N : ℝ) < 2*(r : ℝ) := by
    rw [hr]
    exact retainedCapWindow_lt_twice_radius (R₁+D) L (add_nonneg hR hD) hL.le
  obtain ⟨E,hE,hConj⟩ := compact_quotientBall_recognizes_fullWindow C Γ Δ lΓ lΔ r hRad N hN hQ
  let lΓ' := CoherentLift.restrictLift lΓ (fullWindowSurface Γ N).val.group (fullWindowSurface_le Γ N)
  let lΔ' := CoherentLift.restrictLift lΔ (fullWindowSurface Δ N).val.group (fullWindowSurface_le Δ N)
  have hG := nearby_fricke_count_eq_fullWindow S Z σ Γ lΓ k d L t R₁ D ε hD hL ht hε hWidth hBound
  have hH := nearby_fricke_count_eq_fullWindow S Z σ Δ lΔ k d L t R₁ D ε hD hL ht hε hWidth hBound
  exact hG.trans ((nearbyFrickeWaistCount_eq_of_full_pointed_conjugacy S Z σ k d L t R₁ ε
    hIntrinsic hConj hE lΓ' lΔ').trans hH.symm)

open WP.V5.Local.WPSource WP.V5.Local.AreaRootedBalls WP.V5.Local.InvariantLaw
open WP.V5.Local.SurfaceRooting WP.External

universe u v w

/-- Compact actual Fricke data give the printed nearby-waist ball
observable with no remaining diameter or probe-width premise. -/
theorem compact_actual_nearby_fricke_screen_has_Borel_ball_observable
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
    {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
    (reference : ClassicalWPTypeSource B g n hs) (Y : Set (Fin n))
    (τ : Set (TotalModuli reference.referencePeripheral Y)) (C : QuotientClassicalGeometry)
    (hCompact : IsCompact τ) (hτ : MeasurableSet τ)
    (hIntrinsic : FrickeScreenIntrinsic reference.referencePeripheral Y τ)
    (k : ℕ) (d L t R₁ : ℝ) (hd : 0 < d) (hL : 0 < L) (ht : 0 ≤ t) (hR : 0 ≤ R₁) :
    ∃ (D ε : ℝ) (r : ℝ≥0) (M : ℕ) (F : CompactGHP → ℕ),
      0 ≤ D ∧ 0 < ε ∧ ε ≤ Real.log 2 ∧ (r : ℝ) = R₁+D+L+2 ∧
      Measurable F ∧ (∀ x, F x ≤ M) ∧
      ∀ Γ, F (quotientBall C Γ r) =
        nearbyFrickeWaistCount reference.referencePeripheral Y τ k d L t R₁ ε Γ := by
  obtain ⟨D,hD,hBound⟩ := compact_actual_fricke_screen_retained_bound reference Y τ
    hCompact k d L t hd ht
  obtain ⟨m,b,hb⟩ := exists_actual_fricke_reference_generators reference
  let w := Real.arsinh (1/Real.sinh (L/2))
  let ε := min (1/4) (min (Real.log 2) w)
  have hw : 0 < w :=
    Real.arsinh_pos_iff.mpr (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos hL)))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (Real.log_pos (by norm_num)) hw)
  have hLog : ε ≤ Real.log 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hWidth : ε ≤ w := (min_le_right _ _).trans (min_le_right _ _)
  let r : ℝ≥0 := ⟨R₁+D+L+2,by positivity⟩
  obtain ⟨M,F,hF,hM,hBall⟩ := nearby_fricke_count_has_Borel_ball_observable
    reference.referencePeripheral Y τ C b hb hτ hIntrinsic k d L t R₁ D ε hR hD hL
    ht (min_le_left _ _) hLog hWidth hBound r rfl
  exact ⟨D,ε,r,M,F,hD,hε,hLog,rfl,hF,hM,hBall⟩

/-- On the same original area-rooted WP sequence and limiting IRS, the
nearby screened cap expectations pass at the printed X.1 radius. -/
theorem actual_wp_nearby_fricke_screen_count_mean_tendsto
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
    (B : SourceBundle A hc) {g n : ℕ} {hs₀ : WP.Stable g n}
    (reference : ClassicalWPTypeSource B g n hs₀) (Y : Set (Fin n))
    (τ : Set (TotalModuli reference.referencePeripheral Y)) (C : QuotientClassicalGeometry)
    (hCompact : IsCompact τ) (hτ : MeasurableSet τ)
    (hIntrinsic : FrickeScreenIntrinsic reference.referencePeripheral Y τ)
    (k : ℕ) (d L t R₁ : ℝ) (hd : 0 < d) (hL : 0 < L) (ht : 0 ≤ t) (hR : 0 ≤ R₁)
    (lam : ℝ) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hA : AnnealedAt B C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ j, WP.Stable (gs j) (ns j))
    (hpos : ∀ j, G.wpMeasure (gs j) (ns j) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun j => cuspDensity (gs j) (ns j)) atTop (𝓝 lam)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ Real.log 2 ∧
      Tendsto (fun j => ∫⁻ Γ,
        (nearbyFrickeWaistCount reference.referencePeripheral Y τ k d L t R₁ ε Γ : ℝ≥0∞)
          ∂(surfaceRootedWPLaw B (gs j) (ns j) (hs j))) atTop
        (𝓝 (∫⁻ Γ, (nearbyFrickeWaistCount reference.referencePeripheral Y τ k d L t R₁ ε Γ : ℝ≥0∞) ∂η)) := by
  obtain ⟨D,ε,r,M,F,hD,hε,hLog,hr,hF,hM,hBall⟩ :=
    compact_actual_nearby_fricke_screen_has_Borel_ball_observable reference Y τ C hCompact hτ
      hIntrinsic k d L t R₁ hd hL ht hR
  let ν (j : ℕ) := surfaceRootedWPLaw B (gs j) (ns j) (hs j)
  let (j : ℕ) : IsProbabilityMeasure (ν j) :=
    surfaceRootedWPLaw_isProbability B (gs j) (ns j) (hs j) (hpos j)
  let Q (Γ : SurfaceGroup) := quotientBall C Γ r
  let : IsFiniteMeasure (η.map Q) := Measure.isFiniteMeasure_map η Q
  let (j : ℕ) : IsFiniteMeasure ((ν j).map Q) := Measure.isFiniteMeasure_map (ν j) Q
  have hTV := hA.2 gs ns hs hpos hg hDensity r
  simp only [wpBallLaw_eq_rooted_surface_pushforward,unframedQuotientLaw_ballLaw] at hTV
  have h := WP.V5.Local.ConformalWitness.BadCapMultiplicity.bounded_count_mean_tendsto_of_totalVariation
    F hF M hM (η.map Q) (fun j => (ν j).map Q) hTV
  have hF' : Measurable (fun b => (F b : ℝ≥0∞)) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp hF
  refine ⟨ε,hε,hLog,?_⟩
  simpa only [lintegral_map hF' (measurable_quotientBall C r),Q,hBall] using h

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
