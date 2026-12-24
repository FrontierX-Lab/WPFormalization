import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeBall
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NearbyIntrinsicFrickeBall

/-! The closed X.1 root screen includes the actual waist itself. Its
inside and on-waist witnesses fit the original single primitive budget. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.WordGraphBorel WP.V5.Local.WindowGroup WP.V5.Local.BorderedSource WP.V5.Local.FN
open WP.V5.Local.SamplingCounting WP.V5.Stage1 WP.V5.MeasuredGeometry WP.External.HyperbolicPacking
open WP.V5.Local.AxisIntersection WP.V5.Local.Statements WP.V5.Local.AreaRootedBalls WP.V5.Local.BallBorel
open WP.V5.Local.FullWordCut

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))

private theorem zero_near_fricke_waist_primitive
    (k : ℕ) (d L t ε : ℝ) (Γ : SurfaceGroup) (a : PSL2)
    (ha : nearbyIntrinsicFrickeWaist S Z σ k d L t 0 ε Γ a) :
    IsPrimitiveIn Γ.val.group a ∧ IsAxial a ∧ UpperHalfPlane.I ∈ axisSet a ∧
      displacement a ≤ L := by
  obtain ⟨p,hP,⟨⟨hPrim,_,_,hLen,_,_,_⟩,_⟩,u,⟨hu,huR⟩,_⟩ := ha
  have hAx := p.property.2.1
  rw [hP] at hPrim hLen hAx
  have he : u = UpperHalfPlane.I := dist_le_zero.mp huR
  rw [he] at hu
  have hM : displacement a = pslWaistLength a := by
    obtain ⟨f,hf,P,hP,hA⟩ := hAx
    rw [axisSet_eq_range a f hf P hP hA] at hu
    obtain ⟨x,hx⟩ := hu
    change dist UpperHalfPlane.I (a • UpperHalfPlane.I) = _
    rw [← hx,hA,hf.dist_eq,Real.dist_eq,show x - (x+P) = -P by ring,abs_neg,abs_of_pos hP]
    exact (pslWaistLength_eq_period a f hf P hP hA).symm
  exact ⟨hPrim,hAx,hu,hM.le.trans hLen.2⟩

private theorem root_in_translatedAxis_of_conjugate
    (Γ : SurfaceGroup) {a b : PSL2}
    (h : cuspConjugate Γ a b) (hB : UpperHalfPlane.I ∈ axisSet b) :
    UpperHalfPlane.I ∈ translatedAxis Γ a := by
  obtain ⟨c,hc,he | he⟩ := h
  · rw [he,axisSet_conjugate] at hB
    obtain ⟨v,hv,hVI⟩ := hB
    exact mem_iUnion.mpr ⟨⟨c,hc⟩,v,hv,hVI⟩
  · rw [he,axisSet_conjugate,axisSet_inv] at hB
    obtain ⟨v,hv,hVI⟩ := hB
    exact mem_iUnion.mpr ⟨⟨c,hc⟩,v,hv,hVI⟩

/-- Off-waist cap witnesses and on-waist probes have disjoint original
unoriented classes with one combined displacement budget. -/
theorem closed_root_fricke_count_le_primitiveWindow
    (k : ℕ) (d L t D ε : ℝ) (hD : 0 ≤ D) (Γ : SurfaceGroup)
    (hFinite : (primitiveWindow Γ.val.group (2*D+L)).Finite) :
    intrinsicRootFrickeWaistCount S Z σ k d L t (2*D+L) Γ +
        nearbyIntrinsicFrickeWaistCount S Z σ k d L t 0 ε Γ ≤
      (primitiveWindow Γ.val.group (2*D+L)).ncard := by
  classical
  let m := intrinsicRootFrickeWaistCount S Z σ k d L t (2*D+L) Γ
  let n := nearbyIntrinsicFrickeWaistCount S Z σ k d L t 0 ε Γ
  obtain ⟨a,ha,hA⟩ := (le_intrinsicRootFrickeWaistCount_iff S Z σ k d L t (2*D+L) Γ m).mp le_rfl
  obtain ⟨b,hb,hB⟩ := (le_nearbyIntrinsicFrickeWaistCount_iff S Z σ k d L t 0 ε Γ n).mp le_rfl
  have hLeft (i : Fin m) :
      IsPrimitiveIn Γ.val.group (a i) ∧ IsAxial (a i) ∧
        UpperHalfPlane.I ∉ translatedAxis Γ (a i) ∧ displacement (a i) ≤ 2*D+L := by
    obtain ⟨hDisp,p,hp,hS⟩ := ha i
    have hPrim := hS.1.1
    have hAx := p.property.2.1
    have hNot := p.property.2.2
    rw [hp] at hPrim hAx hNot
    exact ⟨hPrim,hAx,hNot,hDisp⟩
  have hRight (i : Fin n) := zero_near_fricke_waist_primitive S Z σ k d L t ε Γ (b i) (hb i)
  let f : Fin m ⊕ Fin n → ↥hFinite.toFinset := Sum.elim
    (fun i => ⟨a i,hFinite.mem_toFinset.mpr ⟨(hLeft i).1,(hLeft i).2.2.2⟩⟩)
    (fun i => ⟨b i,hFinite.mem_toFinset.mpr ⟨(hRight i).1,(hRight i).2.2.2.trans (by linarith)⟩⟩)
  have eqClass (x y : PSL2) (he : x = y) : cuspConjugate Γ x y :=
    ⟨1,Γ.val.group.one_mem,Or.inl (by simpa only [one_mul,inv_one,mul_one] using he.symm)⟩
  have hLR (i : Fin m) (j : Fin n) (he : a i = b j) : False :=
    (hLeft i).2.2.1 (root_in_translatedAxis_of_conjugate Γ
      (eqClass (a i) (b j) he) (hRight j).2.2.1)
  have hInj : Function.Injective f := by
    intro x y hxy
    have he := congrArg Subtype.val hxy
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        congr 1
        by_contra hne
        exact hA hne (eqClass (a i) (a j) he)
      | inr j =>
        exact (hLR i j he).elim
    | inr i =>
      cases y with
      | inl j =>
        exact (hLR j i he.symm).elim
      | inr j =>
        congr 1
        by_contra hne
        exact hB hne (eqClass (b i) (b j) he)
  have hCard := Fintype.card_le_of_injective f hInj
  simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,← Set.ncard_eq_toFinset_card _ hFinite]
    using hCard

/-- The upper bound in (X.1) applies to the sum of the physical interior
and on-waist counts at the same fixed radius. -/
theorem closed_fricke_count_has_Borel_ball_observable
    (C : QuotientClassicalGeometry) {m : ℕ} (b : Fin m → Deck R.val)
    (hb : Subgroup.closure (range b) = ⊤) (hσ : MeasurableSet σ)
    (k : ℕ) (d L t D ε : ℝ) (hD : 0 ≤ D) (hL : 0 < L) (ht : 0 ≤ t)
    (hε : ε ≤ 1/4) (hLog : ε ≤ Real.log 2) (hWidth : ε ≤ Real.arsinh (1/Real.sinh (L/2)))
    (hBound : FrickeScreenRetainedBound S Z σ k d L t D)
    (r : ℝ≥0) (hr : (r : ℝ) = D+L+2) :
    ∃ (M : ℕ) (F : CompactGHP → ℕ), Measurable F ∧ (∀ x, F x ≤ M) ∧
      (∀ Γ, F (quotientBall C Γ r) =
        intrinsicRootFrickeWaistCount S Z σ k d L t (2*D+L) Γ +
          nearbyIntrinsicFrickeWaistCount S Z σ k d L t 0 ε Γ) ∧
      ∀ (Γ : SurfaceGroup), (primitiveWindow Γ.val.group (2*D+L)).Finite ∧
        (primitiveWindow Γ.val.group (2*D+L)).ncard ≤ M := by
  obtain ⟨_,u,hu,_,hU⟩ := intrinsic_rooted_fricke_count_has_Borel_ball_observable
    S Z σ C b hb hσ k d L t D ht hD hL.le hBound r hr
  obtain ⟨_,v,hv,_,hV⟩ := nearby_intrinsic_fricke_count_has_Borel_ball_observable
    S Z σ C b hb hσ k d L t 0 D ε le_rfl hD hL ht hε hLog hWidth hBound r (by rw [hr,zero_add])
  obtain ⟨M,hM⟩ := rootedPrimitiveBoundTarget.1 (2*D+L) (by positivity)
  let F (x : CompactGHP) := min (u x + v x) M
  refine ⟨M,F,(hu.add hv).min measurable_const,fun _ => min_le_right _ _,?_,?_⟩
  · intro Γ
    obtain ⟨hFinite,hCard⟩ := hM Γ.val.group Γ.property.1 Γ.property.2
    have hLe := (closed_root_fricke_count_le_primitiveWindow S Z σ k d L t D ε hD Γ hFinite).trans hCard
    simp only [F,hU Γ,hV Γ,min_eq_left hLe]
  · exact fun Γ => hM Γ.val.group Γ.property.1 Γ.property.2

open WP.V5.Local.WPSource WP.V5.Local.SurfaceRooting WP.V5.Local.InvariantLaw
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.External
open Filter

universe u v w

/-- A genuine compact screen gives the original closed-root readout.
The same sharp bound counts off-waist roots and roots on the actual waist. -/
theorem compact_actual_closed_fricke_screen_has_Borel_ball_observable
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
    {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
    (reference : ClassicalWPTypeSource B g n hs) (Y : Set (Fin n))
    (τ : Set (TotalModuli reference.referencePeripheral Y)) (C : QuotientClassicalGeometry)
    (hCompact : IsCompact τ) (hτ : MeasurableSet τ)
    (k : ℕ) (d L t : ℝ) (hd : 0 < d) (hL : 0 < L) (ht : 0 ≤ t) :
    ∃ (D ε : ℝ) (r : ℝ≥0) (M : ℕ) (F : CompactGHP → ℕ),
      0 ≤ D ∧ 0 < ε ∧ ε ≤ Real.log 2 ∧ (r : ℝ) = D+L+2 ∧
      Measurable F ∧ (∀ x, F x ≤ M) ∧
      (∀ Γ, F (quotientBall C Γ r) =
        intrinsicRootFrickeWaistCount reference.referencePeripheral Y τ k d L t (2*D+L) Γ +
          nearbyIntrinsicFrickeWaistCount reference.referencePeripheral Y τ k d L t 0 ε Γ) ∧
      ∀ (Γ : SurfaceGroup), (primitiveWindow Γ.val.group (2*D+L)).Finite ∧
        (primitiveWindow Γ.val.group (2*D+L)).ncard ≤ M := by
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
  let r : ℝ≥0 := ⟨D+L+2,by positivity⟩
  obtain ⟨M,F,hF,hM,hBall,hCount⟩ := closed_fricke_count_has_Borel_ball_observable
    reference.referencePeripheral Y τ C b hb hτ k d L t D ε hD hL
    ht (min_le_left _ _) hLog hWidth hBound r rfl
  exact ⟨D,ε,r,M,F,hD,hε,hLog,rfl,hF,hM,hBall,hCount⟩

/-- The original closed-root counts and the event of a cap at the root
transfer under the original WP ball convergence (20.1). -/
theorem actual_wp_closed_fricke_screen_count_and_hit_tendsto
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
    {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
    (reference : ClassicalWPTypeSource B g n hs) (Y : Set (Fin n))
    (τ : Set (TotalModuli reference.referencePeripheral Y)) (C : QuotientClassicalGeometry)
    (hCompact : IsCompact τ) (hτ : MeasurableSet τ)
    (k : ℕ) (d L t : ℝ) (hd : 0 < d) (hL : 0 < L) (ht : 0 ≤ t)
    (lam : ℝ) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hA : AnnealedAt B C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hstable : ∀ j, WP.Stable (gs j) (ns j))
    (hpos : ∀ j, G.wpMeasure (gs j) (ns j) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun j => cuspDensity (gs j) (ns j)) atTop (𝓝 lam)) :
    ∃ D ε : ℝ, 0 ≤ D ∧ 0 < ε ∧
      let N (Γ : SurfaceGroup) :=
        intrinsicRootFrickeWaistCount reference.referencePeripheral Y τ k d L t (2*D+L) Γ +
          nearbyIntrinsicFrickeWaistCount reference.referencePeripheral Y τ k d L t 0 ε Γ
      let μ (j : ℕ) := surfaceRootedWPLaw B (gs j) (ns j) (hstable j)
      Tendsto (fun j => ∫⁻ Γ, (N Γ : ℝ≥0∞) ∂μ j) atTop (𝓝 (∫⁻ Γ, (N Γ : ℝ≥0∞) ∂η)) ∧
      Tendsto (fun j => ((μ j) {Γ | 0 < N Γ}).toReal)
        atTop (𝓝 ((η {Γ | 0 < N Γ}).toReal)) := by
  obtain ⟨D,ε,r,M,F,hD,hε,_,_,hF,hM,hBall,_⟩ :=
    compact_actual_closed_fricke_screen_has_Borel_ball_observable
      reference Y τ C hCompact hτ k d L t hd hL ht
  let μ (j : ℕ) := surfaceRootedWPLaw B (gs j) (ns j) (hstable j)
  let (j : ℕ) : IsProbabilityMeasure (μ j) :=
    surfaceRootedWPLaw_isProbability B (gs j) (ns j) (hstable j) (hpos j)
  let Q (Γ : SurfaceGroup) := quotientBall C Γ r
  let : IsFiniteMeasure (η.map Q) := Measure.isFiniteMeasure_map η Q
  let (j : ℕ) : IsFiniteMeasure ((μ j).map Q) := Measure.isFiniteMeasure_map (μ j) Q
  have hTV := hA.2 gs ns hstable hpos hg hDensity r
  simp only [wpBallLaw_eq_rooted_surface_pushforward,unframedQuotientLaw_ballLaw] at hTV
  refine ⟨D,ε,hD,hε,?_,?_⟩
  · have h := WP.V5.Local.ConformalWitness.BadCapMultiplicity.bounded_count_mean_tendsto_of_totalVariation
      F hF M hM (η.map Q) (fun j => (μ j).map Q) hTV
    have hF' : Measurable (fun c => (F c : ℝ≥0∞)) :=
      (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp hF
    simpa only [lintegral_map hF' (measurable_quotientBall C r),Q,hBall] using h
  · let U := {c : CompactGHP | 0 < F c}
    have hU : MeasurableSet U := measurableSet_lt measurable_const hF
    have hLim : Tendsto (fun j => (((μ j).map Q) U).toReal) atTop (𝓝 (((η.map Q) U).toReal)) := by
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      filter_upwards [Metric.tendsto_nhds.mp hTV δ hδ] with j hj
      rw [Real.dist_eq]
      exact (event_le_totalVariationDistance ((μ j).map Q) (η.map Q) U hU).trans_lt
        (by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (totalVariationDistance_nonneg _ _)] using hj)
    have hEvent : Q ⁻¹' U = {Γ |
        0 < intrinsicRootFrickeWaistCount reference.referencePeripheral Y τ k d L t (2*D+L) Γ +
          nearbyIntrinsicFrickeWaistCount reference.referencePeripheral Y τ k d L t 0 ε Γ} :=
      Set.ext fun Γ => by simp only [mem_preimage,U,mem_ofPred_eq,Q,hBall]
    simpa only [Measure.map_apply (measurable_quotientBall C r) hU,hEvent,Q,μ] using hLim

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
