import Papers.WP.Proof.Local.ActualWindowCapLaw
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalX1CapMeans

/-! Uniform omission bounds and both cap means for the actual generating windows. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section
open Set Metric MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal _root_.Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel WP.V5.Local.Joint
open WP.V5.Local.BallBorel WP.V5.Local.Statements WP.V5.Stage1 WP.V5.MeasuredGeometry
open WP.External.HyperbolicPacking WP.V5.Local.WindowGroup

open WP.V5.Local.WPSource WP.V5.Local.AreaRootedBalls WP.V5.Local.InvariantLaw
open WP.V5.Local.SurfaceRooting WP.External

universe u v w

/-- Bounded generating windows give the printed nearby-waist ball
observable with no remaining diameter or probe-width premise. -/
theorem generated_nearby_ball_observable
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
    {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
    (reference : ClassicalWPTypeSource B g n hs) (Y : Set (Fin n))
    (τ : Set (TotalModuli reference.referencePeripheral Y)) (C : QuotientClassicalGeometry)
    (hWindow : HasUniformGenerators reference.referencePeripheral Y τ) (hτ : MeasurableSet τ)
      (k : ℕ) (d L t R₁ : ℝ) (hd : 0 < d) (hL : 0 < L) (ht : 0 ≤ t) (hR : 0 ≤ R₁) :
    ∃ (D ε : ℝ) (r : ℝ≥0) (M : ℕ) (F : CompactGHP → ℕ),
      0 ≤ D ∧ 0 < ε ∧ ε ≤ Real.log 2 ∧ (r : ℝ) = R₁+D+L+2 ∧
      Measurable F ∧ (∀ x, F x ≤ M) ∧
      ∀ Γ, F (quotientBall C Γ r) =
        nearbyIntrinsicFrickeWaistCount reference.referencePeripheral Y τ k d L t R₁ ε Γ := by
  obtain ⟨D,hD,hBound⟩ := window_retained_bound reference Y τ
    hWindow k d L t hd ht
  obtain ⟨m,b,hb⟩ := exists_actual_fricke_reference_generators reference
  let w := Real.arsinh (1/Real.sinh (L/2))
  let ε := min (1/4) (min (Real.log 2) w)
  have hw : 0 < w :=
    Real.arsinh_pos_iff.mpr (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos hL)))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (Real.log_pos (by norm_num)) hw)
  have hLog : ε ≤ Real.log 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hWidth : ε ≤ w := (min_le_right _ _).trans (min_le_right _ _)
  let r : ℝ≥0 := ⟨R₁+D+L+2,by positivity⟩
  obtain ⟨M,F,hF,hM,hBall⟩ := nearby_intrinsic_fricke_count_has_Borel_ball_observable
    reference.referencePeripheral Y τ C b hb hτ k d L t R₁ D ε hR hD hL
    ht (min_le_left _ _) hLog hWidth hBound r rfl
  exact ⟨D,ε,r,M,F,hD,hε,hLog,rfl,hF,hM,hBall⟩

/-- On the same original area-rooted WP sequence and limiting IRS, the
nearby screened cap expectations pass at the printed X.1 radius. -/
theorem generated_actual_wp_nearby_intrinsic_fricke_screen_count_mean_tendsto
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
    {H : HyperbolicCurveGeometry.{0, v, w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
    (B : SourceBundle A hc) {g n : ℕ} {hs₀ : WP.Stable g n}
    (reference : ClassicalWPTypeSource B g n hs₀) (Y : Set (Fin n))
    (τ : Set (TotalModuli reference.referencePeripheral Y)) (C : QuotientClassicalGeometry)
    (hWindow : HasUniformGenerators reference.referencePeripheral Y τ) (hτ : MeasurableSet τ)
      (k : ℕ) (d L t R₁ : ℝ) (hd : 0 < d) (hL : 0 < L) (ht : 0 ≤ t) (hR : 0 ≤ R₁)
    (lam : ℝ) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hA : AnnealedAt B C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ j, WP.Stable (gs j) (ns j))
    (hpos : ∀ j, G.wpMeasure (gs j) (ns j) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun j => cuspDensity (gs j) (ns j)) atTop (𝓝 lam)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ Real.log 2 ∧
      Tendsto (fun j => ∫⁻ Γ,
        (nearbyIntrinsicFrickeWaistCount reference.referencePeripheral Y τ k d L t R₁ ε Γ : ℝ≥0∞)
          ∂(surfaceRootedWPLaw B (gs j) (ns j) (hs j))) atTop
        (𝓝 (∫⁻ Γ, (nearbyIntrinsicFrickeWaistCount reference.referencePeripheral Y τ k d L t R₁
          ε Γ : ℝ≥0∞) ∂η)) := by
  obtain ⟨D,ε,r,M,F,hD,hε,hLog,hr,hF,hM,hBall⟩ :=
    generated_nearby_ball_observable reference Y
      τ C hWindow hτ
      k d L t R₁ hd hL ht hR
  let ν (j : ℕ) := surfaceRootedWPLaw B (gs j) (ns j) (hs j)
  let (j : ℕ) : IsProbabilityMeasure (ν j) :=
    surfaceRootedWPLaw_isProbability B (gs j) (ns j) (hs j) (hpos j)
  let Q (Γ : SurfaceGroup) := quotientBall C Γ r
  let : IsFiniteMeasure (η.map Q) := Measure.isFiniteMeasure_map η Q
  let (j : ℕ) : IsFiniteMeasure ((ν j).map Q) := Measure.isFiniteMeasure_map (ν j) Q
  have hTV := hA.2 gs ns hs hpos hg hDensity r
  simp only [wpBallLaw_eq_rooted_surface_pushforward,unframedQuotientLaw_ballLaw] at hTV
  have h :=
    WP.V5.Local.ConformalWitness.BadCapMultiplicity.bounded_count_mean_tendsto_of_totalVariation
    F hF M hM (η.map Q) (fun j => (ν j).map Q) hTV
  have hF' : Measurable (fun b => (F b : ℝ≥0∞)) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp hF
  refine ⟨ε,hε,hLog,?_⟩
  simpa only [lintegral_map hF' (measurable_quotientBall C r),Q,hBall] using h

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end

section
open Set MeasureTheory Filter
open scoped ENNReal _root_.Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.AreaRootedBalls WP.V5.Local.InvariantLaw WP.V5.Local.SurfaceRooting
open WP.V5.Local.Statements WP.V5.MeasuredGeometry

universe v w

/-- No proximity test on a chosen interior point appears in the original
accepted near-waist mean. The true closed waist distance determines it. -/
theorem generated_actual_wp_native_near_accepted_cap_count_mean_tendsto
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
    {Hgeo : HyperbolicCurveGeometry.{0, v, w} G} {A : AmbientRealization Hgeo}
    {hc : CompleteAmbient A}
    (B : SourceBundle A hc) {j : ℕ} {hStable : WP.Stable 0 (j + 3)}
    (ref : ClassicalWPTypeSource B 0 (j + 3) hStable) (Z : Set (Fin (j + 3)))
    (σ : Set (TotalModuli ref.referencePeripheral Z)) (C : QuotientClassicalGeometry)
    (hWindow : HasUniformGenerators ref.referencePeripheral Z σ) (hσ : MeasurableSet σ)
    (d L t r : ℝ) (hd : 0 < d) (hL : 0 < L) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (lam : ℝ) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hA : AnnealedAt B C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hpos : ∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam)) :
    let N := nativeNearbyAcceptedCapCount ref Z σ d L r
    let μ (i : ℕ) := surfaceRootedWPLaw B (gs i) (ns i) (hs i)
    Tendsto (fun i => ∫⁻ Γ, N Γ ∂μ i) atTop (𝓝 (∫⁻ Γ, N Γ ∂η)) := by
  obtain ⟨ε,hε,hLog,hMean⟩ :=
    generated_actual_wp_nearby_intrinsic_fricke_screen_count_mean_tendsto B ref Z σ C
    hWindow hσ (j + 2) d L t r hd hL ht hr lam η hA gs ns hs hpos hg hDensity
  let N := nearbyIntrinsicFrickeWaistCount ref.referencePeripheral Z σ (j + 2) d L t r ε
  have hCount (Γ : SurfaceGroup) : nativeNearbyAcceptedCapCount ref Z σ d L r Γ = (N Γ : ℝ≥0∞) :=
    native_nearby_accepted_cap_count_eq_intrinsic_screen ref Z σ Γ
      (WP.V5.Stage1.CoherentLift.classicalLift Γ.val.group Γ.property.2) d L t r ε ht hε hLog
  dsimp only
  simpa only [hCount] using hMean

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end

section
open Set MeasureTheory Filter
open scoped ENNReal _root_.Topology BigOperators
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.Spectral

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  {k : ℕ} {hst : WP.Stable 0 (k + 1)} {R : ClassicalWPTypeSource SB 0 (k + 1) hst}
  {C : ClassicalBorderedTypeSource R}

private theorem one_waist_kernel_univ
    (J : JointBorderedTypeSource C (oneWaistFace k)) (L : LengthFace (k + 1) (oneWaistFace k)) :
    J.kernel L univ = G.wpMeasure 0 (k + 1) L.val univ := by
  rw [J.kernel_at,Measure.map_apply (measurable_moduliSlice R.referencePeripheral L)
    MeasurableSet.univ,
    preimage_univ,← C.measure_map L.val L.nonnegative,
    Measure.map_apply (C.toOriginal L.val L.nonnegative).measurable
      MeasurableSet.univ,preimage_univ]

open WP.V5.Local.ConformalWitness.BadCapMultiplicity

theorem generated_actual_fixed_cap_waist_fricke_density_tight
    {j : ℕ} {hstable : WP.Stable 0 (j + 3)} {ref : ClassicalWPTypeSource SB 0 (j + 3) hstable}
    {D : ClassicalBorderedTypeSource ref} (J : JointBorderedTypeSource D (oneWaistFace (j + 2)))
    (ω : Measure (LengthFace (j + 3) (oneWaistFace (j + 2)))) [IsFiniteMeasure ω]
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (hBox : ∀ᵐ L ∂ω, L.val (Fin.last (j + 2)) ∈ Icc 0 L₀)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ σ : ℕ → Set (TotalModuli ref.referencePeripheral (oneWaistFace (j + 2))),
      Monotone σ ∧ (∀ i, HasUniformGenerators ref.referencePeripheral (oneWaistFace (j + 2)) (σ
        i) ∧ MeasurableSet (σ i)) ∧ (⋃ i, σ i) = univ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ m in atTop,
        (∫⁻ L, ENNReal.ofReal (prelimitCapWaistDensity P (gs m) (ns m) (j + 2) (L.val (Fin.last
          (j + 2)))) *
          ((J.kernel L univ)⁻¹ * J.kernel L (σ i)ᶜ) ∂ω) < ε := by
  obtain ⟨m, b, hb⟩ := exists_actual_fricke_reference_generators ref
  obtain ⟨σ,hMono,hσ,hAll⟩ := generating_screens_exhaust
    ref.referencePeripheral (oneWaistFace (j + 2)) b hb
  refine ⟨σ,hMono,hσ,hAll,?_⟩
  let v (i : ℕ) (L : LengthFace (j + 3) (oneWaistFace (j + 2))) : ℝ≥0∞ :=
    (J.kernel L univ)⁻¹ * J.kernel L (σ i)ᶜ
  have hMeas (i : ℕ) : Measurable (v i) :=
    (J.kernel.measurable_coe MeasurableSet.univ).inv.mul (J.kernel.measurable_coe (hσ i).2.compl)
  have hAnti : Antitone (fun i => (σ i)ᶜ) := fun _ _ h => compl_subset_compl.mpr (hMono h)
  have hInter : ⋂ i, (σ i)ᶜ = ∅ := by rw [← compl_iUnion,hAll,compl_univ]
  have hUnit (L : LengthFace (j + 3) (oneWaistFace (j + 2))) :
      (J.kernel L univ) ≠ ⊤ := by
    rw [one_waist_kernel_univ J L]
    exact G.finite_volume 0 (j + 3) L.val hstable L.nonnegative
  have hVBound (i : ℕ) (L : LengthFace (j + 3) (oneWaistFace (j + 2))) : v i L ≤ 1 := by
    by_cases hz : J.kernel L univ = 0
    · have hZero := measure_mono_null (subset_univ ((σ i)ᶜ)) hz
      simp [v,hZero]
    · calc
        _ ≤ (J.kernel L univ)⁻¹ * J.kernel L univ :=
          mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) zero_le
        _ = 1 := ENNReal.inv_mul_cancel hz (hUnit L)
  have hVLim (L : LengthFace (j + 3) (oneWaistFace (j + 2))) : Tendsto (fun i => v i L) atTop (𝓝
    0) := by
    by_cases hz : J.kernel L univ = 0
    · have hZero (i : ℕ) := measure_mono_null (subset_univ ((σ i)ᶜ)) hz
      simp only [v,hZero,mul_zero,tendsto_const_nhds]
    · have hμ := tendsto_measure_iInter_atTop (μ := J.kernel L)
        (fun i => (hσ i).2.compl.nullMeasurableSet) hAnti
        ⟨0,ne_top_of_le_ne_top (hUnit L) (measure_mono (subset_univ _))⟩
      rw [hInter,measure_empty] at hμ
      simpa only [v,Function.comp_def,mul_zero] using
        (ENNReal.Tendsto.const_mul (a := (J.kernel L univ)⁻¹) hμ
          (Or.inr (ENNReal.inv_ne_top.mpr hz)))
  have hVInt : Tendsto (fun i => ∫⁻ L, v i L ∂ω) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := ω)]
    exact tendsto_lintegral_of_dominated_convergence' (fun _ => 1) (fun i => (hMeas
      i).aemeasurable)
      (fun i => Eventually.of_forall (hVBound i)) (by simp [measure_ne_top])
      (Eventually.of_forall hVLim)
  obtain ⟨B,hB⟩ := (isCompact_Icc.image_of_continuousOn
    ((local_cap_waist_density_continuousOn P G lam hlam.le j).mono (Icc_subset_Ici_self : Icc 0
      L₀ ⊆ Ici 0))).bddAbove
  have hWeights : ∀ᶠ m in atTop, ∀ᵐ L ∂ω,
      ENNReal.ofReal (prelimitCapWaistDensity P (gs m) (ns m) (j + 2) (L.val (Fin.last (j + 2))))
        ≤
        ENNReal.ofReal (B+1) := by
    filter_upwards [actual_fixed_cap_waist_density_uniform P G gs ns hs hg lam hlam hd j L₀ hL₀ 1
      zero_lt_one]
      with m hm
    filter_upwards [hBox] with L hL
    apply ENNReal.ofReal_le_ofReal
    have hM := hB (mem_image_of_mem (localCapWaistDensity P G lam j) hL)
    have hClose := (abs_lt.mp (hm _ hL)).2
    linarith
  intro ε hε
  have hScale : Tendsto (fun i => ENNReal.ofReal (B+1) * ∫⁻ L, v i L ∂ω) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ENNReal.Tendsto.const_mul hVInt (a := ENNReal.ofReal (B+1)) (Or.inr ENNReal.ofReal_ne_top))
  filter_upwards [hScale.eventually (gt_mem_nhds hε)] with i hi
  filter_upwards [hWeights] with m hm
  apply lt_of_le_of_lt ?_ hi
  rw [← lintegral_const_mul' _ (v i) ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae (hm.mono (fun L hL => mul_le_mul_of_nonneg_right hL zero_le))

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end

section
open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal _root_.Topology BigOperators
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Joint
open WP.V5.Local.Representation WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.Stage1.PositivePlanar
open WP.V5.RootRegularity WP.V5.OuterAssembly WP.V5.GenuineChildCut WP.V5.Local.CutSlot
open WP.V5.CutEdgeReindex

private theorem oneWaistLengthFace_last (k : ℕ) (x : PositiveLengths 1) :
    (oneWaistLengthFace k x).val (Fin.last k) = x.val 0 := by
  rw [show Fin.last k = Fin.natAdd k (0 : Fin 1) by rfl]
  change Fin.append (fun _ : Fin k => (0:ℝ)) x.val (Fin.natAdd k (0 : Fin 1)) = x.val 0
  exact Fin.append_right _ _ _

private theorem measurable_oneWaistLengthFace (k : ℕ) : Measurable (oneWaistLengthFace k) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change Measurable (fun x : PositiveLengths 1 => (Fin.append (fun _ : Fin k => (0:ℝ)) x.val)
      (Fin.castAdd 1 j))
    simp only [Fin.append_left]
    exact measurable_const
  · intro j
    change Measurable (fun x : PositiveLengths 1 => (Fin.append (fun _ : Fin k => (0:ℝ)) x.val)
      (Fin.natAdd k j))
    simp only [Fin.append_right]
    exact (measurable_pi_apply j).comp measurable_subtype_coe

private theorem continuous_oneBoundaryEnd (P : WP.PsiTheory) (g k : ℕ) :
    Continuous (oneBoundaryEnd P g k) := by
  have h (i : Fin (k + 1)) : Continuous (fun L : ℝ => Fin.append (fun _ : Fin k => (0:ℝ)) (fun _
    : Fin 1 => L) i) := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left]
      exact continuous_const
    · intro j
      simp only [Fin.append_right]
      exact continuous_id
  unfold oneBoundaryEnd WP.boundaryVolumeModel
  apply continuous_finsetSum
  intro d _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact ((h i).pow _).div_const _

private theorem continuous_prelimitCapWaistDensity (P : WP.PsiTheory) (g n k : ℕ) :
    Continuous (prelimitCapWaistDensity P g n k) := by
  unfold prelimitCapWaistDensity
  exact (((continuous_const.mul continuous_id).mul
    (continuous_oneBoundaryEnd P 0 k)).mul
    (continuous_oneBoundaryEnd P g (n-k))).div_const _

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}

/-- Uniform generating-window removal for the original one-edge prelimit density,
integrated against the literal ordered positive-edge Lebesgue measure. -/
theorem generated_actual_fixed_cap_waist_outside_fricke_tight_for_edge_box
    {j : ℕ} {hstable : WP.Stable 0 (j + 3)} {ref : ClassicalWPTypeSource SB 0 (j + 3) hstable}
    {D : ClassicalBorderedTypeSource ref} (J : JointBorderedTypeSource D (oneWaistFace (j + 2)))
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ σ : ℕ → Set (TotalModuli ref.referencePeripheral (oneWaistFace (j + 2))),
      Monotone σ ∧ (∀ i, HasUniformGenerators ref.referencePeripheral (oneWaistFace (j + 2)) (σ
        i) ∧ MeasurableSet (σ i)) ∧ (⋃ i, σ i) = univ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ m in atTop,
        (∫⁻ x, ENNReal.ofReal (prelimitCapWaistDensity P (gs m) (ns m) (j + 2) (x.val 0)) *
          ((J.kernel (oneWaistLengthFace (j + 2) x) univ)⁻¹ *
           J.kernel (oneWaistLengthFace (j + 2) x) (σ i)ᶜ) ∂orderedLengthMeasure 1 L₀) < ε := by
  let f := oneWaistLengthFace (j + 2)
  let μ := orderedLengthMeasure 1 L₀
  let ω := μ.map f
  let : IsFiniteMeasure μ := finite_orderedLengthMeasure 1 L₀
  let : IsFiniteMeasure ω := Measure.isFiniteMeasure_map μ f
  have hf : Measurable f := measurable_oneWaistLengthFace (j + 2)
  have hLast : Measurable (fun L : LengthFace (j + 3) (oneWaistFace (j + 2)) => L.val (Fin.last
    (j + 2))) :=
    (measurable_pi_apply _).comp measurable_subtype_coe
  have hBox : ∀ᵐ L ∂ω, L.val (Fin.last (j + 2)) ∈ Icc 0 L₀ := by
    apply (ae_map_iff hf.aemeasurable (measurableSet_Icc.preimage hLast)).mpr
    have he : ∀ᵐ x ∂μ, x ∈ physicalBox 1 L₀ := ae_restrict_mem (measurableSet_physicalBox 1 L₀)
    filter_upwards [he] with x hx
    rw [oneWaistLengthFace_last]
    exact ⟨(x.property 0).le,hx 0⟩
  obtain ⟨σ,hMono,hMeas,hExhaust,hTight⟩ :=
    generated_actual_fixed_cap_waist_fricke_density_tight J ω L₀ hL₀ hBox gs ns hs hg lam hlam hd
  refine ⟨σ,hMono,hMeas,hExhaust,?_⟩
  intro ε hε
  filter_upwards [hTight ε hε] with i hi
  filter_upwards [hi] with m hm
  have hWeight := ENNReal.measurable_ofReal.comp
    ((continuous_prelimitCapWaistDensity P (gs m) (ns m) (j + 2)).measurable.comp hLast)
  have hNorm := (J.kernel.measurable_coe MeasurableSet.univ).inv.mul
    (J.kernel.measurable_coe (hMeas i).2.compl)
  let ψ (L : LengthFace (j + 3) (oneWaistFace (j + 2))) :=
    ENNReal.ofReal (prelimitCapWaistDensity P (gs m) (ns m) (j + 2) (L.val (Fin.last (j + 2)))) *
      ((J.kernel L univ)⁻¹ * J.kernel L (σ i)ᶜ)
  have hψ : Measurable ψ := hWeight.mul hNorm
  change (∫⁻ L, ψ L ∂μ.map f) < ε at hm
  rw [lintegral_map hψ hf] at hm
  simpa only [ψ,oneWaistLengthFace_last,f,μ] using hm

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end

section
open Set MeasureTheory Filter
open scoped ENNReal _root_.Topology BigOperators UpperHalfPlane MatrixGroups
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.ParabolicMean
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.Stage1.PositivePlanar
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.RandomGeometry WP.V5.OuterAssembly WP.V5.CutEdgeReindex

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W)
  (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (j : ℕ)

local notation "B₀" m => A.model (gs m) (ns m)
local notation "Γ₀" m => SB.group (gs m) (ns m) (hs m)
local notation "β" m => sourceCuspEquiv W (gs m) (ns m) (hs m)
local notation "Blocks" m => PlanarLabelBlocks (ns m) 1 (fun _ => j + 2)
local notation "D[" m ", " f "]" => generalPlanarStarCut (gs m) (ns m) 1 (fun _ => j + 2) f
local notation "stD[" m ", " f ", " hg "]" => generalPlanarStarCut_stable
  (gs m) (ns m) 1 (fun _ => j + 2) f hg (fun _ => by omega)
local notation "cap" => Fin.succ (0 : Fin 1)

/-- Uniform generating-window removal for the interior-root mass of the original
fixed-type WP cap on the original normalized area-rooted surfaces. -/
theorem generated_actual_wp_offFricke_inside_root_uniform_small
    (C : QuotientClassicalGeometry) (L : ℝ) (hL : 0 ≤ L)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (hsCap : WP.Stable 0 (j + 3))
    (J : JointBorderedTypeSource (S.typeSource 0 (j + 3) hsCap) (oneWaistFace (j + 2))) :
    let R := (W.typeData 0 (j + 3) hsCap).referencePeripheral
    ∃ σ : ℕ → Set (TotalModuli R (oneWaistFace (j + 2))),
      Monotone σ ∧ (∀ i, HasUniformGenerators R (oneWaistFace (j + 2)) (σ i) ∧ MeasurableSet (σ
        i)) ∧ (⋃ i, σ i) = univ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ m in atTop,
        ∃ (hg₂ : 2 ≤ gs m) (F : ∀ (f : Blocks m) (p : ActualPoint A hc (β m) D[m,f] L),
          PieceTuple (G:=G) D[m,f] (actualLengths A hc (β m) D[m,f] L p).val),
          (∀ (f : Blocks m) (p : ActualPoint A hc (β m) D[m,f] L),
            ∃ a : MulticurveCutData.Isomorphism (actualDescriptor A hc (β m) D[m,f] L p) D[m,f],
              cutOffIntrinsicFrickeScreen R (σ i) W S D[m,f] stD[m,f,hg₂] cap
                (decode A hc (β m) D[m,f] L W S stD[m,f,hg₂] (F f) p) =
                  physicalOffIntrinsicFrickeScreen R (σ i)
                    (actualPiece A hc (β m) D[m,f] L p (a.vertexEquiv.symm cap)).model.surface) ∧
          (∫⁻ X, ∫⁻ q, (∑ f : Blocks m,
              originalOffFrickeInsideRootSum hc (hs m) L W S D[m,f] stD[m,f,hg₂]
                R (σ i) cap (F f) j X q) ∂WP.V5.Local.Representation.areaRootLaw ((Γ₀ m) X)
                ∂wpProbability G (gs m) (ns m)) < ε := by
  dsimp only
  obtain ⟨σ,hMono,hSets,hCover,hTight⟩ :=
    generated_actual_fixed_cap_waist_outside_fricke_tight_for_edge_box J L hL gs ns hs hg lam
      hlam hd
  refine ⟨σ,hMono,hSets,hCover,?_⟩
  intro ε hε
  let U := ENNReal.ofReal (localFiniteCapArea j)
  have hU : U+1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩
  have hδ : 0 < ε/(U+1) := ENNReal.div_pos hε.ne' hU
  filter_upwards [hTight _ hδ] with i hi
  filter_upwards [hi,hg.eventually_ge_atTop (j + 3),(tendsto_order.mp hd).1 0 hlam] with m hm hmG
    hmD
  have hn : 1 ≤ ns m := by
    by_contra h
    have h0 : ns m = 0 := by omega
    simp [h0] at hmD
  have hVolume := WP.Critical.cut_volumeModel_pos P (gs m) (ns m) hn (hs m)
  have hg₃ : 3 ≤ gs m := by omega
  have hArea : 2 * ENNReal.ofReal (localFiniteCapArea (j + 2-2)) <
      ENNReal.ofReal (physicalArea (gs m) (ns m)) := by
    have hG : (j : ℝ)+3 ≤ (gs m : ℝ) := by exact_mod_cast hmG
    have hN : 0 ≤ (ns m : ℝ) := Nat.cast_nonneg _
    rw [Nat.add_sub_cancel,show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply (ENNReal.ofReal_lt_ofReal_iff (physicalArea_pos _ _ (hs m))).mpr
    unfold localFiniteCapArea physicalArea
    calc
      _ = (2*Real.pi) * (2*((j : ℝ)+1)) := by ring
      _ < _ := mul_lt_mul_of_pos_left (by linarith) (by positivity)
  obtain ⟨r,b,hb⟩ := exists_actual_fricke_reference_generators (W.typeData 0 (j + 3) hsCap)
  obtain ⟨F,hRead,hMean⟩ := actual_wp_offFricke_inside_root_mean_le hc (hs m) L W S
    (by omega : 2 ≤ j + 2) hsCap J (σ i) hg₃ hVolume C hArea (hSets i).2 b hb
  refine ⟨by omega,F,hRead,hMean.trans_lt ?_⟩
  rw [Nat.add_sub_cancel]
  have hProduct := ENNReal.mul_lt_of_lt_div hm
  rw [mul_comm] at hProduct
  exact (mul_le_mul_of_nonneg_right (le_add_right (le_refl U)) zero_le).trans_lt hProduct

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end

section
open Set MeasureTheory Filter
open scoped ENNReal _root_.Topology BigOperators UpperHalfPlane MatrixGroups
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.SurfaceRooting WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.FN
open WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.ParabolicMean
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.Stage1.PositivePlanar
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.RandomGeometry WP.V5.OuterAssembly WP.V5.CutEdgeReindex

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W)
  (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (j : ℕ)

/-- Uniformly along the paper's original finite-density WP sequence, the
mean number of original root-containing caps discarded by the compact
Fricke screen tends to zero along a Borel window exhaustion. -/
theorem generated_actual_wp_native_root_offFricke_uniform_small
    (C : QuotientClassicalGeometry) (d L : ℝ) (hL : 0 ≤ L)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (hsCap : WP.Stable 0 (j + 3))
    (J : JointBorderedTypeSource (S.typeSource 0 (j + 3) hsCap) (oneWaistFace (j + 2))) :
    let R := (W.typeData 0 (j + 3) hsCap).referencePeripheral
    ∃ σ : ℕ → Set (TotalModuli R (oneWaistFace (j + 2))),
      Monotone σ ∧ (∀ i, HasUniformGenerators R (oneWaistFace (j + 2)) (σ i) ∧ MeasurableSet (σ
        i)) ∧ (⋃ i, σ i) = univ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ m in atTop,
        (∫⁻ Γ, nativeOpenCapRootCount
          (fun p => ¬groupInIntrinsicFrickeScreen R _ (σ i) (waistSideGroup p))
          j d L Γ ∂surfaceRootedWPLaw SB (gs m) (ns m) (hs m)) < ε := by
  dsimp only
  let R := (W.typeData 0 (j + 3) hsCap).referencePeripheral
  obtain ⟨σ,hMono,hSets,hExhaust,hSmall⟩ :=
    generated_actual_wp_offFricke_inside_root_uniform_small hc W S gs ns hs j C L hL hg lam hlam
      hd hsCap J
  obtain ⟨k,b,hb⟩ := exists_actual_fricke_reference_generators (W.typeData 0 (j + 3) hsCap)
  refine ⟨σ,hMono,hSets,hExhaust,?_⟩
  intro ε hε
  filter_upwards [hSmall ε hε] with i hi
  filter_upwards [hi] with m hm
  obtain ⟨hg₂,F,hRead,hMean⟩ := hm
  have hMeas := (measurable_native_open_cap_omissions R (oneWaistFace (j + 2)) (σ i) b hb
    (hSets i).2 j d L 0).1
  exact (actual_wp_offFricke_count_mean_le_of_labelled_fibres hc W S (hs m) hg₂ L R (σ i)
    F hRead d hMeas).trans_lt hMean

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end

section
open Set MeasureTheory Filter
open scoped _root_.Topology BigOperators ENNReal MatrixGroups UpperHalfPlane
universe v w z

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.SurfaceRooting WP.V5.Local.FrameRight WP.V5.Local.TupleIntegral
open WP.V5.Local.ParabolicMean WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel
open WP.V5.Local.Statements WP.V5.Local.FN WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
  {H : HyperbolicCurveGeometry.{0, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}

/-- On the original WP area-rooted sequence the combined moduli and
unit-horocycle depth omissions have uniformly vanishing mean. -/
theorem generated_actual_wp_native_cap_root_omissions_uniform_small
    (T : MulticurveTopology.{0, v, w, z} G H) (MI : MirzakhaniIntegration G H T)
    (W : ClassicalWPSource SB) (S : ClassicalBorderedSlices W) (C : QuotientClassicalGeometry)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (j : ℕ) (d L : ℝ) (hL : 0 ≤ L)
    (hsCap : WP.Stable 0 (j + 3))
    (J : JointBorderedTypeSource (S.typeSource 0 (j + 3) hsCap) (oneWaistFace (j + 2))) :
    let R := (W.typeData 0 (j + 3) hsCap).referencePeripheral
    ∃ σ : ℕ → Set (TotalModuli R (oneWaistFace (j + 2))),
      Monotone σ ∧ (∀ i, HasUniformGenerators R (oneWaistFace (j + 2)) (σ i) ∧ MeasurableSet (σ
        i)) ∧ (⋃ i, σ i) = univ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ t : ℝ in atTop, ∀ᶠ m in atTop,
        (∫⁻ Γ, nativeOpenCapRootCount (fun p =>
          ¬(groupInIntrinsicFrickeScreen R _ (σ i) (waistSideGroup p) ∧ ¬waistSideDeepCusp p t))
          j d L Γ ∂surfaceRootedWPLaw SB (gs m) (ns m) (hs m)) < ε := by
  dsimp only
  let R := (W.typeData 0 (j + 3) hsCap).referencePeripheral
  obtain ⟨σ,hMono,hSets,hExhaust,hComp⟩ := generated_actual_wp_native_root_offFricke_uniform_small
    hc W S gs ns hs j C d L hL hg lam hlam hd hsCap J
  have hDepth := actual_wp_native_root_depth_uniform_small T MI W S gs ns hs hg lam hlam hd j d L
    hL
  obtain ⟨r,b,hb⟩ := exists_actual_fricke_reference_generators (W.typeData 0 (j + 3) hsCap)
  refine ⟨σ,hMono,hSets,hExhaust,?_⟩
  intro ε hε
  have hHalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  filter_upwards [hComp _ hHalf] with i hi
  filter_upwards [hDepth _ hHalf] with t ht
  filter_upwards [hi,ht] with m hm hmt
  have hMeas := (measurable_native_open_cap_omissions R (oneWaistFace (j + 2)) (σ i) b hb
    (hSets i).2 j d L t).1
  refine (lintegral_mono (native_open_cap_root_omission_le_sum R (oneWaistFace (j + 2)) (σ i) j d
    L t)).trans_lt ?_
  rw [lintegral_add_left hMeas,←ENNReal.add_halves ε]
  exact ENNReal.add_lt_add hm hmt

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end

section
open Set MeasureTheory Filter
open scoped ENNReal _root_.Topology BigOperators UpperHalfPlane MatrixGroups
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.SurfaceRooting WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.FN
open WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.ParabolicMean
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.Stage1.PositivePlanar
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.RandomGeometry WP.V5.OuterAssembly WP.V5.CutEdgeReindex

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W)
  (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (j : ℕ)

/-- The literal nearby-waist cap count omitted by the bounded-generator Fricke
screen has uniformly vanishing mean on the original WP rooting. -/
theorem generated_actual_wp_native_near_offFricke_uniform_small
    (d L r : ℝ) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (hsCap : WP.Stable 0 (j + 3))
    (J : JointBorderedTypeSource (S.typeSource 0 (j + 3) hsCap) (oneWaistFace (j + 2))) :
    let R := (W.typeData 0 (j + 3) hsCap).referencePeripheral
    ∃ σ : ℕ → Set (TotalModuli R (oneWaistFace (j + 2))),
      Monotone σ ∧ (∀ i, HasUniformGenerators R (oneWaistFace (j + 2)) (σ i) ∧ MeasurableSet (σ
        i)) ∧ (⋃ i, σ i) = univ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ m in atTop,
        (∫⁻ Γ, nativeNearbyOffFrickeCapCount R _ (σ i) j d L r Γ
          ∂surfaceRootedWPLaw SB (gs m) (ns m) (hs m)) < ε := by
  dsimp only
  let R := (W.typeData 0 (j + 3) hsCap).referencePeripheral
  obtain ⟨σ,hMono,hSets,hExhaust,hTight⟩ :=
    generated_actual_fixed_cap_waist_outside_fricke_tight_for_edge_box J L hL gs ns hs hg lam
      hlam hd
  obtain ⟨k,b,hb⟩ := exists_actual_fricke_reference_generators (W.typeData 0 (j + 3) hsCap)
  refine ⟨σ,hMono,hSets,hExhaust,?_⟩
  intro ε hε
  let U := ENNReal.ofReal (2*L*Real.sinh r)
  have hU : U+1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩
  have hδ : 0 < ε/(U+1) := ENNReal.div_pos hε.ne' hU
  filter_upwards [hTight _ hδ] with i hi
  filter_upwards [hi,hg.eventually_ge_atTop 3,(tendsto_order.mp hd).1 0 hlam] with m hm hmG hmD
  have hn : 1 ≤ ns m := by
    by_contra h
    have h0 : ns m = 0 := by omega
    simp [h0] at hmD
  have hVolume := WP.Critical.cut_volumeModel_pos P (gs m) (ns m) hn (hs m)
  obtain ⟨F,hRead,hMean⟩ := actual_wp_offFricke_near_root_mean_le hc (hs m) L r W S
    (by omega : 2 ≤ j + 2) hsCap J (σ i) hmG hVolume hr (hSets i).2 b hb
  have hMeas := measurable_nativeNearbyOffFrickeCapCount R (oneWaistFace (j + 2)) (σ i) b hb
    (hSets i).2 j d L r
  refine ((actual_wp_offFricke_near_count_mean_le_of_labelled_fibres hc W S (hs m)
    (by omega) L R (σ i) F hRead d r hMeas).trans hMean).trans_lt ?_
  have hProduct := ENNReal.mul_lt_of_lt_div hm
  rw [mul_comm] at hProduct
  exact (mul_le_mul_of_nonneg_right (le_add_right (le_refl U)) zero_le).trans_lt hProduct

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end

section
open Set MeasureTheory Filter
open scoped ENNReal _root_.Topology
universe v w z

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BasedCarrier
open WP.V5.Local.AreaRootedBalls WP.V5.Local.InvariantLaw WP.V5.Local.SurfaceRooting
open WP.V5.Local.Statements WP.V5.MeasuredGeometry WP.Topology.StandardOrientable
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.External.ShortFillingGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
  {H : HyperbolicCurveGeometry.{0, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W₀) {j : ℕ} (hsCap : WP.Stable 0 (j + 3))

local notation "R" => ClassicalWPTypeSource.referencePeripheral (W₀.typeData 0 (j + 3) hsCap)
local notation "Z" => oneWaistFace (j + 2)

/-- On the same physical planar infinite-area limiting surface, both
original prelimit omissions tend to zero and the kept caps exhaust the
actual fixed-type rooted count. -/
theorem generated_actual_wp_native_cap_root_count_mean_tendsto
    (T : MulticurveTopology.{0, v, w, z} G H) (MI : MirzakhaniIntegration G H T)
    (J : JointBorderedTypeSource (S.typeSource 0 (j + 3) hsCap) Z)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (lam : ℝ) (hlam : 0 < lam) (hA : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (hGeo : ∀ᵐ Γ ∂η, area Γ univ = ⊤ ∧ ∀ (K : Set (OrbitSurface Γ)), IsCompact K →
      ∀ (D : Set K) (g m : ℕ), Nonempty (PairModel K D g m) → g = 0)
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hpos : ∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam))
    (d L : ℝ) (hd : 0 < d) (hL : 0 ≤ L) :
    let N := nativeOpenCapRootCount (fun _ => True) j d L
    let μ (i : ℕ) := surfaceRootedWPLaw SB (gs i) (ns i) (hs i)
    Tendsto (fun i => ∫⁻ Γ, N Γ ∂μ i) atTop (𝓝 (∫⁻ Γ, N Γ ∂η)) := by
  obtain ⟨σ,hMono,hSets,hExhaust,hSmall⟩ :=
    generated_actual_wp_native_cap_root_omissions_uniform_small
    T MI W₀ S C gs ns hs hg lam hlam hDensity j d L hL hsCap J
  let N := nativeOpenCapRootCount (fun _ => True) j d L
  let μ (m : ℕ) := surfaceRootedWPLaw SB (gs m) (ns m) (hs m)
  let P₀ (i : ℕ) (t : ℝ) (p : WaistSideRoot) :=
    groupInIntrinsicFrickeScreen R Z (σ i) (waistSideGroup p) ∧ ¬waistSideDeepCusp p t
  let A₀ (i : ℕ) := nativeOpenCapRootCount (P₀ i i) j d L
  let U (m : ℕ) := ∫⁻ Γ, N Γ ∂μ m
  let M (i m : ℕ) := ∫⁻ Γ, A₀ i Γ ∂μ m
  let V (i : ℕ) := ∫⁻ Γ, A₀ i Γ ∂η
  obtain ⟨k,b,hb⟩ := exists_actual_fricke_reference_generators (W₀.typeData 0 (j + 3) hsCap)
  have hMask (i : ℕ) (t : ℝ) : MeasurableSet {p | P₀ i t p} :=
    ((measurableSet_groupInIntrinsicFrickeScreen R Z (σ i) b hb (hSets i).2).preimage
      measurable_waistSideGroup).inter
      (measurableSet_waistSideDeepCusp.preimage (measurable_id.prodMk (measurable_const (a :=
        t)))).compl
  have hMeas (i : ℕ) : Measurable (A₀ i) := measurable_nativeOpenCapRootCount _ (hMask i i) j d L
  have hMark {i i' : ℕ} (hi : i ≤ i') {t t' : ℝ} (ht : t ≤ t') (p : WaistSideRoot) :
      P₀ i t p → P₀ i' t' p := fun h =>
    ⟨groupInIntrinsicFrickeScreen_mono R Z (hMono hi) _ h.1,not_waistSideDeepCusp_mono ht _ h.2⟩
  have hMon : Monotone A₀ := by
    intro i i' hi Γ
    exact nativeOpenCapRootCount_mono (hMark hi (Nat.cast_le.mpr hi)) j d L Γ
  have hSup : (∫⁻ Γ, N Γ ∂η) = ⨆ i, V i := by
    calc
      (∫⁻ Γ, N Γ ∂η) = ∫⁻ Γ, ⨆ i, A₀ i Γ ∂η := by
        apply lintegral_congr_ae
        filter_upwards [hGeo] with Γ hΓ
        exact native_cap_root_count_eq_sup_compact_fricke_depth W₀ hsCap Γ
          (WP.V5.Stage1.CoherentLift.classicalLift Γ.val.group Γ.property.2)
          hΓ.1 hΓ.2 σ hMono hExhaust d L
      _ = _ := lintegral_iSup hMeas hMon
  change Tendsto U atTop (𝓝 (∫⁻ Γ, N Γ ∂η))
  rw [hSup]
  refine tendsto_cap_mean_of_vanishing_screen_omission U M V (fun i => ?_) (fun i => ?_) ?_
  · exact (window_actual_wp_native_accepted_cap_count_and_hit_tendsto SB (W₀.typeData 0 (j + 3)
    hsCap)
      Z (σ i) C (hSets i).1 (hSets i).2 d L i hd hL (Nat.cast_nonneg i) lam η hA gs ns hs hpos hg
        hDensity).1
  · exact Filter.Eventually.of_forall fun m => lintegral_mono fun Γ =>
      (nativeOpenCapRootCount_screen_bounds (P₀ i i) j d L Γ).1
  · intro ε hε
    obtain ⟨i,hi⟩ := Filter.Eventually.exists (hSmall ε hε)
    obtain ⟨t,ht⟩ := Filter.Eventually.exists hi
    obtain ⟨q,hq⟩ := exists_nat_ge t
    let n := max i q
    have hin : i ≤ n := le_max_left _ _
    have htn : t ≤ (n : ℝ) := hq.trans (Nat.cast_le.mpr (le_max_right _ _))
    refine ⟨n,?_⟩
    filter_upwards [ht] with m hm
    have h := lintegral_mono (μ := μ m) fun Γ =>
      (nativeOpenCapRootCount_screen_bounds (P₀ n n) j d L Γ).2.trans
        (add_le_add_right (nativeOpenCapRootCount_mono
          (fun p h => fun hp => h (hMark hin htn p hp)) j d L Γ) _)
    rw [lintegral_add_left (hMeas n)] at h
    exact h.trans (add_le_add_right hm.le _)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end

section
open Set MeasureTheory Filter
open scoped ENNReal _root_.Topology
universe v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BasedCarrier
open WP.V5.Local.AreaRootedBalls WP.V5.Local.InvariantLaw WP.V5.Local.SurfaceRooting
open WP.V5.Local.Statements WP.V5.MeasuredGeometry WP.Topology.StandardOrientable
open WP.V5.Local.ConformalWitness.FiniteCuspCap

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
  {H : HyperbolicCurveGeometry.{0, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W₀) {j : ℕ} (hsCap : WP.Stable 0 (j + 3))

local notation "R" => ClassicalWPTypeSource.referencePeripheral (W₀.typeData 0 (j + 3) hsCap)
local notation "Z" => oneWaistFace (j + 2)

/-- Under the actual planar infinite-area limiting law, uniform removal
of the original compact omitted event yields the genuine unscreened
fixed-type nearby cap mean. -/
theorem generated_actual_wp_native_near_cap_count_mean_tendsto
    (J : JointBorderedTypeSource (S.typeSource 0 (j + 3) hsCap) Z)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (lam : ℝ) (hlam : 0 < lam) (hA : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (hGeo : ∀ᵐ Γ ∂η, area Γ univ = ⊤ ∧ ∀ (K : Set (OrbitSurface Γ)), IsCompact K →
      ∀ (D : Set K) (g m : ℕ), Nonempty (PairModel K D g m) → g = 0)
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hpos : ∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam))
    (d L r : ℝ) (hd : 0 < d) (hL : 0 < L) (hr : 0 ≤ r) :
    let N := nativeNearbyCapCount (fun _ => True) j d L r
    let μ (i : ℕ) := surfaceRootedWPLaw SB (gs i) (ns i) (hs i)
    Tendsto (fun i => ∫⁻ Γ, N Γ ∂μ i) atTop (𝓝 (∫⁻ Γ, N Γ ∂η)) := by
  obtain ⟨σ,hMono,hSets,hExhaust,hSmall⟩ :=
    generated_actual_wp_native_near_offFricke_uniform_small
    hc W₀ S gs ns hs j d L r hL.le hr hg lam hlam hDensity hsCap J
  let N := nativeNearbyCapCount (fun _ => True) j d L r
  let μ (m : ℕ) := surfaceRootedWPLaw SB (gs m) (ns m) (hs m)
  let A₀ (i : ℕ) := nativeNearbyCapCount (groupInIntrinsicFrickeScreen R Z (σ i)) j d L r
  let U (m : ℕ) := ∫⁻ Γ, N Γ ∂μ m
  let M (i m : ℕ) := ∫⁻ Γ, A₀ i Γ ∂μ m
  let V (i : ℕ) := ∫⁻ Γ, A₀ i Γ ∂η
  obtain ⟨k,b,hb⟩ := exists_actual_fricke_reference_generators (W₀.typeData 0 (j + 3) hsCap)
  have hMeas (i : ℕ) : Measurable (A₀ i) := measurable_nativeNearbyCapCount _
    (measurableSet_groupInIntrinsicFrickeScreen R Z (σ i) b hb (hSets i).2) j d L r
  have hMon : Monotone A₀ := by
    intro i i' hi Γ
    exact nativeNearbyCapCount_mono (groupInIntrinsicFrickeScreen_mono R Z (hMono hi)) j d L r Γ
  have hSup : (∫⁻ Γ, N Γ ∂η) = ⨆ i, V i := by
    calc
      (∫⁻ Γ, N Γ ∂η) = ∫⁻ Γ, ⨆ i, A₀ i Γ ∂η := by
        apply lintegral_congr_ae
        filter_upwards [hGeo] with Γ hΓ
        exact native_nearby_cap_count_eq_sup_compact_fricke W₀ hsCap Γ
          (WP.V5.Stage1.CoherentLift.classicalLift Γ.val.group Γ.property.2)
          hΓ.1 hΓ.2 σ hMono hExhaust d L r
      _ = _ := lintegral_iSup hMeas hMon
  change Tendsto U atTop (𝓝 (∫⁻ Γ, N Γ ∂η))
  rw [hSup]
  refine tendsto_cap_mean_of_vanishing_screen_omission U M V (fun i => ?_) (fun i => ?_) ?_
  · exact generated_actual_wp_native_near_accepted_cap_count_mean_tendsto SB (W₀.typeData 0 (j +
    3) hsCap)
      Z (σ i) C (hSets i).1 (hSets i).2 d L 0 r hd hL le_rfl hr lam η hA gs ns hs hpos hg hDensity
  · exact Filter.Eventually.of_forall fun m => lintegral_mono fun Γ =>
      (nativeNearbyCapCount_screen_bounds (groupInIntrinsicFrickeScreen R Z (σ i)) j d L r Γ).1
  · intro ε hε
    obtain ⟨i,hi⟩ := Filter.Eventually.exists (hSmall ε hε)
    refine ⟨i,?_⟩
    filter_upwards [hi] with m hm
    have h := lintegral_mono (μ := μ m) fun Γ =>
      (nativeNearbyCapCount_screen_bounds (groupInIntrinsicFrickeScreen R Z (σ i)) j d L r Γ).2
    rw [lintegral_add_left (hMeas i)] at h
    exact h.trans (add_le_add_right hm.le _)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end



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

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open Set MeasureTheory Filter
open scoped ENNReal _root_.Topology


open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.AreaRootedBalls
open WP.V5.Local.InvariantLaw WP.V5.Local.SurfaceRooting WP.V5.Local.Statements
open WP.V5.MeasuredGeometry
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.Topology.StandardOrientable

open WP.V5.Local.HyperbolicLaw WP.V5.Stage1.NativeQuotient

/-- All fixed cap types and both root tests on the same planar limit law. -/
theorem joint_window_counts (lam : ℝ) (hlam : 0 < lam) :
    let C := quotientClassicalGeometry
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt B₀ C lam (unframedQuotientLaw C η) ∧
      ∀ (j : ℕ) (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i)),
      (∀ i, (G₀).wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0) →
      Tendsto gs atTop atTop →
      Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam) →
      ∀ d L r : ℝ, 0 < d → 0 < L → 0 ≤ r →
        let U := nativeOpenCapRootCount (fun _ => True) j d L
        let N := nativeNearbyCapCount (fun _ => True) j d L r
        let μ (i : ℕ) := surfaceRootedWPLaw B₀ (gs i) (ns i) (hs i)
        Tendsto (fun i => ∫⁻ Γ, U Γ ∂μ i) atTop (𝓝 (∫⁻ Γ, U Γ ∂η)) ∧
        Tendsto (fun i => ∫⁻ Γ, N Γ ∂μ i) atTop (𝓝 (∫⁻ Γ, N Γ ∂η)) := by
  let C := quotientClassicalGeometry
  let S := (markedBoundarySource J₀).slices
  obtain ⟨η, hη, _, hIRS, _, hA, _, _, hGeo⟩ :=
    WP.V5.Local.JointPlanarFamily.exists_same_actual_planar_infinite_annealed_quenched
      A₀ T₀ AC₀ B₀ W₀ μ₀ S C lam hlam
  let : IsProbabilityMeasure η := hη
  have hSurface : ∀ᵐ Γ ∂η, area Γ univ = ⊤ ∧ ∀ (K : Set (OrbitSurface Γ)), IsCompact K →
      ∀ (D : Set K) (g m : ℕ), Nonempty (PairModel K D g m) → g = 0 :=
    hGeo.mono (fun _ h => ⟨h.2, h.1⟩)
  refine ⟨η, hη, hIRS, hA, ?_⟩
  intro j gs ns hs hpos hg hDensity d L r hd hL hr
  have hc : WP.Stable 0 (j + 3) := by unfold WP.Stable; omega
  let J := S.joint 0 (j + 3) hc (oneWaistFace (j + 2))
  exact ⟨generated_actual_wp_native_cap_root_count_mean_tendsto W₀ S hc T₀ μ₀ J C η
      lam hlam hA hSurface gs ns hs hpos hg hDensity d L hd hL.le,
    generated_actual_wp_native_near_cap_count_mean_tendsto W₀ S hc J C η
      lam hlam hA hSurface gs ns hs hpos hg hDensity d L r hd hL hr⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
