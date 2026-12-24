import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualO2Cutoff
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningOldScreen
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.PositiveBMZSelectedTrial
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SubcubicDegreeOneIntrinsicScreen
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreCapPoisson
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingVagueLowerTail
import Papers.WP.Proof.Local.ActualSourceCuspLabels

/-! The original subcubic regime uses the native N.2 screen, the
proved O.2 opening, and the same independently measured BMZ chart. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology BigOperators Classical
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.Probability
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.PointPrefix WP.V5.DenseShifts WP.V5.DenseGeometry
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.CuspOpening WP.Geometry.HyperbolicThin WP.RandomGeometry WP.V5.GenuineChildCut
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry OpeningHead WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.DenseScales WP.V5.EndpointWaists
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspRelative WP.V5.Stage1.FermiCollar.ClassicalTargets

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (T : MulticurveTopology.{u,v,w,z} G H)
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (readout : P2SpectrumReadout W hG) (Slices : ClassicalBorderedSlices W)
  (MI : MirzakhaniIntegration G H T) (C₀ : CollarGeometry G H T) (n : ℕ → ℕ)
  (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
    ParabolicCuspClass (chosenAmbientWPLift W g (n g) X).group)
local notation "OldWP" g:max => G.Moduli g (n g) (fun _=>0)
local notation "μ" g:max => wpProbability G g (n g)

include MI in
/-- Original finite-window area and energy budgets on almost every actual positive BMZ fibre. -/
theorem original_subcubic_physical_opening_chart_of_bmz
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (F : ClassicalFiniteGeometrySource)
    (D : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)),
      ClassicalFiniteWPDictionary SB N hs (W.typeData 0 (N+2) hs) F)
    (hChoquet₀ : ∀ (N : ℕ) (Q : Set FiniteTree), AnalyticSet Q →
      NullMeasurableSet Q (fixedSizeTreeMeasure 0 N))
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) (hArea : BiLipschitzFaceAreaComparison)
    (hHeat : ClassicalHyperbolicHeatTimeOne)
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (Metric.ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (hCap : ClosedPlanarBoundaryCapping) (hResistance : PlanarResistanceCountComparison)
    (hBC : ClassicalBCOldRootDelaunay)
    (BMZ : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)) {L : ℝ} (hL : 0 < L),
      ClassicalPositiveBMZChart (Slices.typeSource 0 (N+2) hs) hL) :
    ∃ Cₐ Cₑ Cₙ : ℝ, 0 ≤ Cₐ ∧ 0 < Cₑ ∧ 0 ≤ Cₙ ∧
      OriginalSubcubicPhysicalOpeningChart (W := W) Slices T n capCircumference Cₐ Cₑ Cₙ := by
  obtain ⟨M,u₀,C,hu₀,hC,hOld⟩ := wp_original_old_opening_screen_at_sqrt_size W T MI Slices F D
    hChoquet₀ hMin hHess hBow hArea hHeat hBishop hCap hResistance hBC
  obtain ⟨ε,C',hε,hC',hOpen⟩ := original_actual_finite_degree_one_opening_cutoff
  let Cₐ := max (2*C) C'
  let Cₑ := max (2*C) (C'*(M:ℝ)^2)
  have hA : 0 ≤ Cₐ := le_trans hC'.le (le_max_right _ _)
  have hE : 0 < Cₑ := lt_of_lt_of_le (by positivity : 0 < 2*C) (le_max_left _ _)
  refine ⟨Cₐ,Cₑ,C,hA,hE,hC.le,?_⟩
  intro ρ hρ
  obtain ⟨hKtop,_,_,hHtop,hLY⟩ := subcubic_collapse_cutoff_scales P n hn hCollapse hsub capCircumference
  have hWaist := hLY.const_mul (2*ρ)
  simp only [mul_zero] at hWaist
  filter_upwards [hKtop.eventually_ge_atTop (max 3 (u₀^2)),hHtop.eventually_ge_atTop 0,
    hWaist.eventually_lt_const hε,eventually_ge_atTop (1:ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hKscale hH hSmall hg hn₂
  dsimp only
  let K := (denseCollapseCutoffs P g (n g)).1
  let L₀ := 2*ρ*(denseCollapseCutoffs P g (n g)).2.1
  let H := (denseCollapseCutoffs P g (n g)).2.2
  let Y := H+2+capCircumference⁻¹
  let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L₀))
  let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L₀^2*Y))
  have hK : 3 ≤ K := (le_max_left _ _).trans hKscale
  have hK₀ : 0 < K := by linarith only [hK]
  have hY : 1 < Y := by
    dsimp only [Y]
    linarith only [hH,inv_nonneg.mpr capCircumference_pos.le]
  have hY₀ := zero_lt_one.trans hY
  change (2*ρ)*((denseCollapseCutoffs P g (n g)).2.1*Y) < ε at hSmall
  have hSmall' : L₀*Y ≤ ε := by
    change (2*ρ*(denseCollapseCutoffs P g (n g)).2.1)*Y ≤ ε
    rw [mul_assoc]
    exact hSmall.le
  intro j o
  let N := j.val+1
  let k := j.val+2
  let u := Real.sqrt ((N:ℝ)+2)
  let L := capScoreRadius P g (n g) k ρ
  have hMark : capMark g (n g) k ∈ Icc (1:ℝ) 2 := by
    have hIndex := j.property
    change j.val ∈ capScoreMarkIndices g (n g) (Icc (1:ℝ) 2) at hIndex
    unfold capScoreMarkIndices at hIndex
    simp only [Finset.mem_filter] at hIndex
    exact hIndex.2
  obtain ⟨hLower₀,hUpper₀⟩ := subcubic_cap_size_band P hg hn₂ hMark
  have hNK : (N:ℝ) = (k:ℝ)-1 := by
    dsimp only [N,k]
    push_cast
    ring
  have hLower : K ≤ (N:ℝ) := hNK.symm ▸ hLower₀
  have hUpper : (N:ℝ) ≤ 2*K := hNK.symm ▸ hUpper₀
  have hN : 2 ≤ N := by
    exact_mod_cast (show (2:ℝ) ≤ (N:ℝ) by linarith only [hLower,hK])
  let hs : WP.Stable 0 (N+2) := by unfold WP.Stable; omega
  have hU : u₀ ≤ u := by
    apply (sq_le_sq₀ (by linarith only [hu₀]) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    have hKK : u₀^2 ≤ K := (le_max_right _ _).trans hKscale
    linarith only [hLower,hKK]
  obtain ⟨oldBad,_,hBad,hTrial⟩ := hOld N hN hs hU
  have hDen := (dense_parameters_positive P g (n g) hg hn₂).2.2.2.2
  have hL : L ≤ L₀ := by
    change ρ*((k:ℝ)-1)/denseS P g (n g) ≤ L₀
    calc
      _ ≤ ρ*(2*K)/denseS P g (n g) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUpper₀ hρ.le) hDen.le
      _ = _ := by
        change ρ*(2*K)/denseS P g (n g) = 2*ρ*(K/denseS P g (n g))
        ring
  filter_upwards [ae_restrict_mem (measurableSet_positiveWaistWindow L)] with x hx
  have hLength : x.val 0 ≤ L₀ := (hx 0).trans hL
  have hxY : x.val 0 * Y ≤ ε :=
    (mul_le_mul_of_nonneg_right hLength hY₀.le).trans hSmall'
  obtain ⟨realize,hm,hDom,hTransport⟩ :=
    original_cap_bmz_degree_one_trial_transfer Slices T hN hs F (D N hs) o x
      (BMZ N hs (x.property 0))
  refine ⟨SB,hs,W.typeData 0 (N+2) hs,F,D N hs,realize,oldBad,hm,hDom,?_,?_⟩
  · convert hBad using 5
    dsimp only [N,u]
    push_cast
    ring
  filter_upwards [hTrial,hTransport] with X hTrial hTransfer
  intro hBadCap
  left
  by_contra hNot
  obtain ⟨ht,v,φ,hv,_,hφ,hRange,hArea₀,hEnergy₀,hPeriod,hHigh⟩ := hTrial hNot
  let t : Common.StrictFiniteTree 0 := ⟨((D N hs).encode X).1,ht⟩
  have hLocal := hOpen t (F.realize t) (x.property 0) hY hxY φ M hφ hRange (hHigh H hH)
  apply (hTransfer ht a e ?_) hBadCap
  intro l
  obtain ⟨ψ,hCont,hLip,hR,hPlateau,hArea₁,hEnergy₁⟩ := hLocal l
  refine ⟨ψ,hCont,hLip,hR,hPlateau,hArea₁.trans ((add_le_add hArea₀ le_rfl).trans ?_),
    hEnergy₁.trans ((add_le_add hEnergy₀ le_rfl).trans ?_)⟩
  · rw [←ENNReal.ofReal_add (by positivity : 0 ≤ C*u) (mul_nonneg hC'.le (x.property 0).le)]
    apply ENNReal.ofReal_le_ofReal
    have hu : u ≤ 2*Real.sqrt K := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt hK₀.le,Real.sq_sqrt (by positivity)]
      linarith only [hK,hUpper]
    have hA₁ : C*u ≤ Cₐ*Real.sqrt K := calc
      _ ≤ C*(2*Real.sqrt K) := mul_le_mul_of_nonneg_left hu hC.le
      _ = (2*C)*Real.sqrt K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    have hA₂ : C'*x.val 0 ≤ Cₐ*L₀ := (mul_le_mul_of_nonneg_left hLength hC'.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ((x.property 0).le.trans hLength))
    exact (add_le_add hA₁ hA₂).trans_eq (by ring)
  · have hlogu := Real.log_pos (hu₀.trans_le hU)
    rw [←ENNReal.ofReal_add (by positivity : 0 ≤ C/Real.log u)
      (by positivity : 0 ≤ C'*(M:ℝ)^2*(x.val 0)^2*Y)]
    apply ENNReal.ofReal_le_ofReal
    have hlogK : 0 < Real.log K := Real.log_pos (by linarith only [hK])
    have hLog := Real.log_le_log hK₀ (show K ≤ (N:ℝ)+2 by linarith only [hLower])
    have huSq : u^2 = (N:ℝ)+2 := Real.sq_sqrt (by positivity)
    rw [←huSq,Real.log_pow] at hLog
    norm_num at hLog
    have hE₁ : C/Real.log u ≤ Cₑ*(Real.log K)⁻¹ := by
      rw [←div_eq_mul_inv,div_le_div_iff₀ hlogu hlogK]
      calc
        _ ≤ C*(2*Real.log u) := mul_le_mul_of_nonneg_left hLog hC.le
        _ = (2*C)*Real.log u := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hlogu.le
    have hL₀ : 0 ≤ L₀ := (x.property 0).le.trans hLength
    have hXSq := (sq_le_sq₀ (x.property 0).le hL₀).mpr hLength
    have hE₂ : C'*(M:ℝ)^2*(x.val 0)^2*Y ≤ Cₑ*(L₀^2*Y) := calc
      _ ≤ C'*(M:ℝ)^2*L₀^2*Y := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hXSq (by positivity)) hY₀.le
      _ = (C'*(M:ℝ)^2)*(L₀^2*Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact (add_le_add hE₁ hE₂).trans_eq (by ring)

include Slices MI C₀ in
/-- The fixed-radius spectral shortfall comparison on the actual original
WP sample. The positive degree-one chart and both cutoff inputs are realized
by the same BMZ geometry and N.1/O.2 constructions as the original collapse. -/
theorem original_subcubic_wp_fixed_score_prefix_of_bmz_and_native_opening
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (n g)),
      WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W
        (chosenAmbientWPLift W g (n g)) (β g) hs)
    (F : ClassicalFiniteGeometrySource)
    (D : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)),
      ClassicalFiniteWPDictionary SB N hs (W.typeData 0 (N+2) hs) F)
    (hChoquet₀ : ∀ (N : ℕ) (Q : Set FiniteTree), AnalyticSet Q →
      NullMeasurableSet Q (fixedSizeTreeMeasure 0 N))
    (hChoquet : ∀ (ι : Type) [Countable ι] (m : Measure (ι → ℝ)) (U : Set (ι → ℝ)),
      AnalyticSet U → NullMeasurableSet U m)
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) (hArea : BiLipschitzFaceAreaComparison)
    (hHeat : ClassicalHyperbolicHeatTimeOne)
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (Metric.ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (hCap : ClosedPlanarBoundaryCapping) (hResistance : PlanarResistanceCountComparison)
    (hBC : ClassicalBCOldRootDelaunay)
    (BMZ : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)) {L : ℝ} (hL : 0 < L),
      ClassicalPositiveBMZChart (Slices.typeSource 0 (N+2) hs) hL)
    (R : ℝ) (hR : 0 < R) (r : ℕ) (Q : ℝ≥0) (hQ : 0 < Q) :
    limsup (fun g => (μ g) {X | (readout.point g (n g) X).count
        ℝ≥0 (nnrealPrefixWindow Q) < r}) atTop ≤
      limsup (fun g => (μ g) {X | Fintype.card
        (NativeScoreCapCandidatesAtLift A hc T X R (Ioc 1 2)
          (chosenAmbientWPLift W g (n g) X) (β g X)) < r}) atTop := by
  obtain ⟨Cₐ,Cₑ,Cₙ,hA,hE,hN,hPhysicalChart⟩ :=
    original_subcubic_physical_opening_chart_of_bmz T W Slices MI n hn hCollapse hsub F D
      hChoquet₀ hMin hHess hBow hArea hHeat hBishop hCap hResistance hBC BMZ
  let Z (g : ℕ) := (μ g) {X | (readout.point g (n g) X).count
    ℝ≥0 (nnrealPrefixWindow Q) < r}
  let C (g : ℕ) := (μ g) {X | Fintype.card (NativeScoreCapCandidates A hc T (β g) X R (Ioc 1 2)) < r}
  change limsup Z atTop ≤ limsup C atTop
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  have hCompare := original_subcubic_wp_fixed_score_prefix_of_degree_one_chart_ae W hG readout Slices T MI C₀ n β
    hn hCollapse hsub hLabels capCircumference Cₐ Cₑ Cₙ capCircumference_pos hA hE hN
    (original_subcubic_joint_opening_chart W Slices T n capCircumference Cₐ Cₑ Cₙ hChoquet hPhysicalChart)
    R hR r Q hQ (η:ℝ) (by exact_mod_cast hη)
  have h : ∀ᶠ g in atTop, Z g ≤ C g + (η:ℝ≥0∞) := by simpa [Z,C] using hCompare
  exact (limsup_le_limsup h).trans_eq
    (limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault))

include Slices MI C₀ in
/-- The original subcubic spectral window follows on the physical cap
fibre from the original old WP cutoff screen and the actual O.2 cutoff. -/
theorem original_subcubic_wp_spectral_prefix_of_bmz_and_native_opening
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (n g)),
      WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W
        (chosenAmbientWPLift W g (n g)) (β g) hs)
    (F : ClassicalFiniteGeometrySource)
    (D : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)),
      ClassicalFiniteWPDictionary SB N hs (W.typeData 0 (N+2) hs) F)
    (hChoquet₀ : ∀ (N : ℕ) (Q : Set FiniteTree), AnalyticSet Q →
      NullMeasurableSet Q (fixedSizeTreeMeasure 0 N))
    (hChoquet : ∀ (ι : Type) [Countable ι] (m : Measure (ι → ℝ)) (U : Set (ι → ℝ)),
      AnalyticSet U → NullMeasurableSet U m)
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) (hArea : BiLipschitzFaceAreaComparison)
    (hHeat : ClassicalHyperbolicHeatTimeOne)
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (Metric.ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (hCap : ClosedPlanarBoundaryCapping) (hResistance : PlanarResistanceCountComparison)
    (hBC : ClassicalBCOldRootDelaunay)
    (BMZ : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)) {L : ℝ} (hL : 0 < L),
      ClassicalPositiveBMZChart (Slices.typeSource 0 (N+2) hs) hL) :
    ∀ (r : ℕ) (J : ℝ≥0), 0<J →
      Tendsto (fun g => (μ g).real {X | (readout.point g (n g) X).count
        ℝ≥0 (nnrealPrefixWindow J) < r}) atTop (𝓝 0) := by
  intro r J hJ
  let Z (g : ℕ) := (μ g) {X | (readout.point g (n g) X).count
    ℝ≥0 (nnrealPrefixWindow J) < r}
  let c := (capMarkGammaLaw : Measure ℝ).real (Ioc (1:ℝ) 2)
  have hcPos : 0 < c := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    apply ne_of_gt
    change 0 < (volume.withDensity (ProbabilityTheory.gammaPDF (1/2) 1)) (Ioc (1:ℝ) 2)
    rw [withDensity_apply _ measurableSet_Ioc]
    have hMeas : Measurable (ProbabilityTheory.gammaPDF (1/2) 1) :=
      ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_gammaPDFReal _ _)
    apply (lintegral_pos_iff_support hMeas).mpr
    have h : Ioc (1:ℝ) 2 ⊆ Function.support (ProbabilityTheory.gammaPDF (1/2) 1) := by
      intro x hx
      have hx₀ : 0 < x := zero_lt_one.trans hx.1
      apply ne_of_gt
      rw [ProbabilityTheory.gammaPDF_of_nonneg hx₀.le]
      positivity
    have hpos : 0 < ((volume : Measure ℝ).restrict (Ioc (1:ℝ) 2)) (Ioc (1:ℝ) 2) := by
      rw [Measure.restrict_apply_self,Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    exact hpos.trans_le (measure_mono h)
  let m (d : ℕ) := (d:ℝ)^2*c
  have hm : Tendsto m atTop atTop := by
    have h := ((tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop)).const_mul_atTop hcPos
    simpa only [Function.comp_apply,m,mul_comm] using h
  have hTail := (WP.V5.Stage1.LiteralCutTransplant.finite_poisson_lower_tail_tendsto_zero r).comp hm
  have hBound : limsup Z atTop ≤ (0:ℝ≥0∞) := by
    apply ENNReal.le_of_forall_pos_le_add
    intro η hη _
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (hTail.eventually_lt_const (show 0 < (η:ℝ) by exact_mod_cast hη))
    let R : ℝ≥0 := (N+1:ℕ)
    have hR : 0 < R := by dsimp only [R]; positivity
    have h := original_subcubic_wp_fixed_score_prefix_of_bmz_and_native_opening T W hG readout Slices MI C₀
      n β hn hCollapse hsub hLabels F D hChoquet₀ hChoquet hMin hHess hBow hArea
      hHeat hBishop hCap hResistance hBC BMZ (R:ℝ) (by exact_mod_cast hR) r J hJ
    have hLimit := original_native_fixed_score_cap_shortfall A hc T W Slices MI C₀ n β R 1 2
      hn hsub hLabels (by norm_num) (by norm_num) r
    change Tendsto (fun g => (μ g) {X | Fintype.card
      (NativeScoreCapCandidatesAtLift A hc T X (R : ℝ) (Ioc 1 2)
        (chosenAmbientWPLift W g (n g) X) (β g X)) < r}) atTop _ at hLimit
    rw [hLimit.limsup_eq] at h
    have hSmall : Real.exp (-((R:ℝ)^2*c)) *
        (∑ k ∈ Finset.range r, ((R:ℝ)^2*c)^k/(k.factorial:ℝ)) ≤ (η:ℝ) := by
      simpa only [m,R,NNReal.coe_natCast,Function.comp_apply]
        using (hN (N+1) (by omega)).le
    exact h.trans (by simpa only [zero_add,ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hSmall)
  have hT : Tendsto Z atTop (𝓝 0) := tendsto_of_le_liminf_of_limsup_le bot_le hBound
  simpa only [Function.comp_def,Z,measureReal_def,ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal (by norm_num : (0:ℝ≥0∞) ≠ ⊤)).tendsto.comp hT


include MI in
/-- The (P.3) bound on the original marked score window, for actual
caps failing the complete physical area-energy-waist cutoff. The
count agrees almost everywhere with the Borel count on the same WP law. -/
theorem original_subcubic_p3_physical_bad_cap_window
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (n g)),
      WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W
        (chosenAmbientWPLift W g (n g)) (β g) hs)
    (F : ClassicalFiniteGeometrySource)
    (D : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)),
      ClassicalFiniteWPDictionary SB N hs (W.typeData 0 (N+2) hs) F)
    (hChoquet₀ : ∀ (N : ℕ) (Q : Set FiniteTree), AnalyticSet Q →
      NullMeasurableSet Q (fixedSizeTreeMeasure 0 N))
    (hChoquet : ∀ (ι : Type) [Countable ι] (m : Measure (ι → ℝ)) (U : Set (ι → ℝ)),
      AnalyticSet U → NullMeasurableSet U m)
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) (hArea : BiLipschitzFaceAreaComparison)
    (hHeat : ClassicalHyperbolicHeatTimeOne)
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (Metric.ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (hCap : ClosedPlanarBoundaryCapping) (hResistance : PlanarResistanceCountComparison)
    (hBC : ClassicalBCOldRootDelaunay)
    (BMZ : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)) {L : ℝ} (hL : 0 < L),
      ClassicalPositiveBMZChart (Slices.typeSource 0 (N+2) hs) hL)
    (R : ℝ) (hR : 0<R) :
    ∃ Cₐ Cₑ Cₙ Cₒ : ℝ, 0≤Cₐ ∧ 0<Cₑ ∧ 0≤Cₙ ∧ 0<Cₒ ∧
      let bound (g : ℕ) :=
        let K := (denseCollapseCutoffs P g (n g)).1
        let H₀ := (denseCollapseCutoffs P g (n g)).2.2
        ENNReal.ofReal (4*R^2*(Cₙ*(K^(-1/6:ℝ)*Real.log K)+Cₒ/H₀^2)+(R^4/4)*
          (denseQ g (n g)*areaMoment P 4 (WP.RandomGeometry.primitiveSaddleX g (n g))/denseS P g (n g)^4))
      Tendsto bound atTop (𝓝 0) ∧ ∀ᶠ g in atTop,
        let K := (denseCollapseCutoffs P g (n g)).1
        let L₀ := 2*R*(denseCollapseCutoffs P g (n g)).2.1
        let H₀ := (denseCollapseCutoffs P g (n g)).2.2
        let Y := H₀ + 2 + capCircumference⁻¹
        let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L₀))
        let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L₀^2*Y))
        let I := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
        let L := fun j : I => capScoreRadius P g (n g) (j.val+2) R
        let O := fun j : I => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
        let lift := chosenAmbientWPLift W g (n g)
        ∃ F : ∀ j : I, ∀ o : O j, OriginalCapChildFamilyAtLift T (hc := hc) (L j) lift (β g) o,
          (∀ j o, PointwiseReindexedFamilyAtLift A hc lift (β g) (T.cut o.val) (L j)
            W Slices (T.cut_stable o.val) (F j o)) ∧
          let B := fun X : OldWP g =>
            ∑ j : I, ((nativeRejectedCapCandidatesAtLift A hc T (L j) X (j.val+2) lift (β g)
              (F j) (fun o x => physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
                (originalCapOrbitChild T o) x a e)).card : ℝ≥0∞)
          AEMeasurable B (μ g) ∧ (∫⁻ X, B X ∂(μ g)) ≤ bound g ∧ (μ g) {X | 1 ≤ B X} ≤ bound g := by
  obtain ⟨Cₐ,Cₑ,Cₙ,hA,hE,hN,hPhysicalChart⟩ :=
    original_subcubic_physical_opening_chart_of_bmz T W Slices MI n hn hCollapse hsub F D
      hChoquet₀ hMin hHess hBow hArea hHeat hBishop hCap hResistance hBC BMZ
  have hChart := original_subcubic_exact_joint_opening_chart W Slices T n
    capCircumference Cₐ Cₑ Cₙ hChoquet hPhysicalChart
  obtain ⟨Cₒ,hCₒ,hWindow⟩ := original_subcubic_bad_cap_mean_of_exact_joint_opening_chart W Slices T MI n β
    hn hCollapse hsub hLabels R capCircumference Cₐ Cₑ Cₙ hR hN hChart
  refine ⟨Cₐ,Cₑ,Cₙ,Cₒ,hA,hE,hN,hCₒ,
    original_subcubic_screen_mean_majorant_tendsto_zero P n hn hCollapse hsub R Cₙ Cₒ,?_⟩
  filter_upwards [hWindow] with g h
  dsimp only at h ⊢
  obtain ⟨C,_,hFam,_,hMeas,hMean,hMarkov,hAE⟩ := h
  refine ⟨C,hFam,hMeas.aemeasurable.congr hAE.symm,
    (lintegral_congr_ae hAE).trans_le hMean,?_⟩
  refine (measure_congr ?_).trans_le hMarkov
  filter_upwards [hAE] with X hX
  exact congrArg (fun s : ℝ≥0∞ => 1 ≤ s) hX

end WP.V5.DenseCapCount
