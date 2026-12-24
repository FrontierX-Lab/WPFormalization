import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverDegreeOneIntrinsicScreen
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningOldScreen

/-! The crossover branch uses the proved old exception estimate.
The remaining opening input is measured degree-one realization and
pointwise transport on that same physical positive surface. -/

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
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspRelative WP.V5.Stage1.FermiCollar.ClassicalTargets

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (T : MulticurveTopology.{u,v,w,z} G H)
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (readout : P2SpectrumReadout W hG) (Slices : ClassicalBorderedSlices W)
  (MI : MirzakhaniIntegration G H T) (C₀ : CollarGeometry G H T) (n : ℕ → ℕ)
  (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
    ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)
local notation "OldWP" g:max => G.Moduli g (n g) (fun _=>0)
local notation "μ" g:max => wpProbability G g (n g)

private theorem opening_cutoff_budget_mono {R : CofiniteSurfaceGroup} {m : ℕ}
    {P : PeripheralSystem R.val m} {L : Fin m → ℝ}
    {a₀ e₀ a e : ℝ≥0∞} (ha : a₀ ≤ a) (he : e₀ ≤ e) (X : Moduli P L) :
    moduliHasOpeningCutoff a₀ e₀ X → moduliHasOpeningCutoff a e X := by
  refine Quot.inductionOn X (fun rho => ?_)
  change HasActualCoreOpeningCutoff (markedImage rho) a₀ e₀ →
    HasActualCoreOpeningCutoff (markedImage rho) a e
  intro h l
  obtain ⟨φ,hCont,hLip,hRange,hPlateau,hArea,hEnergy⟩ := h l
  exact ⟨φ,hCont,hLip,hRange,hPlateau,hArea.trans ha,hEnergy.trans he⟩

private theorem physical_opening_accepts_larger_budgets {g k : ℕ}
    (o : OriginalCapOrbit T (g:=g) (n:=n g) (k:=k)) (x : PositiveLengths 1)
    (X : OriginalCapFibre T o x) {a₀ e₀ a e : ℝ≥0∞} (ha : a₀ ≤ a) (he : e₀ ≤ e) :
    X ∉ physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
      (originalCapOrbitChild T o) x a₀ e₀ →
    X ∉ physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
      (originalCapOrbitChild T o) x a e := by
  let D := T.cut o.val
  let c := originalCapOrbitChild T o
  let Q := ((Slices.typeSource _ _ ((T.cut_stable o.val) c)).toOriginal _
    (cutLengthFace D x c).nonnegative).symm X
  change (¬ ¬ moduliHasOpeningCutoff a₀ e₀ Q) → (¬ ¬ moduliHasOpeningCutoff a e Q)
  exact fun h h' => h (fun ok => h' (opening_cutoff_budget_mono ha he Q ok))

/-- Physical budgets at every actual BMZ opening, for almost every
old sample in almost every selected original waist. -/
def OriginalCubicNativeOpening
    (F : ClassicalFiniteGeometrySource)
    (D : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)),
      ClassicalFiniteWPDictionary SB N hs (W.typeData 0 (N+2) hs) F)
    : Prop :=
  ∀ M : NNReal, ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      let J := ↥(crossoverCapBand g)
      let L := crossoverCapLength g
      let H₀ := crossoverTileThreshold g
      let Y := H₀+2+capCircumference⁻¹
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∀ j : J, ∀ o : O j, ∀ᵐ x ∂positiveWaistWindowMeasure L,
        let N := j.val+1
        ∃ (hs : WP.Stable 0 (N+2))
          (realize : FiniteTree × Equiv.Perm (Fin N) → OriginalCapFibre T o x),
          Measurable realize ∧
          labelledChartConstant N • Measure.map realize (labelledCellSum N) ≤
            G.wpMeasure ((T.cut o.val).genus (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryCount (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o)) ∧
          (∀ᵐ X ∂wpProbability G 0 (N+2),
            originalWPNormalizedTileHeight (D N hs) X ≤ H₀ →
            ∀ ht : Common.StrictAdmissible 0 ((D N hs).encode X).1.1 ((D N hs).encode X).1.2,
              let t : Common.StrictFiniteTree 0 := ⟨((D N hs).encode X).1,ht⟩
              let R := F.realize t
              let Δ := R.cusps.lift.group
              letI := R.cusps.discrete
              letI := R.cusps.free
              ∀ v ∈ oldOpeningRootVoronoiCorner t R, ∀ φ : OrbitSurface Δ → ℝ,
              LipschitzWith M φ → (∀ q, φ q ∈ Icc (0:ℝ) 1) →
              (∀ z : ℍ, OrbitSurface.projection Δ (openingMatrix 0 • z) =
                OrbitSurface.projection Δ z) →
              (∀ y ≥ Y, ∀ (hy : 0 < y) (r : ℝ),
                φ (OrbitSurface.projection Δ (openingRailPoint r y hy)) = 1) →
              (realize ∘ (D N hs).encode) X ∉
                physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
                  (originalCapOrbitChild T o) x
                  (OrbitSurface.area Δ (Function.support φ)+ENNReal.ofReal (C*x.val 0))
                  (weakEnergy Δ (fun q => (φ q:ℂ))+ENNReal.ofReal (C*(M:ℝ)^2*(x.val 0)^2*Y)))

include MI in
/-- The original old cutoff screen and native opening give the actual cubic chart. -/
theorem original_cubic_physical_opening_chart_of_native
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
    (hPasting : OriginalCubicNativeOpening T W Slices n F D) :
    ∃ Cₐ Cₑ Cₙ : ℝ, 0≤Cₐ ∧ 0<Cₑ ∧ 0≤Cₙ ∧
      OriginalCubicPhysicalOpeningChart T (W := W) Slices n capCircumference Cₐ Cₑ Cₙ := by
  obtain ⟨M,u₀,C,hu₀,hC,hOld⟩ :=
    wp_original_old_opening_screen_at_sqrt_size W T MI Slices F D hChoquet₀
      hMin hHess hBow hArea hHeat hBishop hCap hResistance hBC
  obtain ⟨C',hC',hOpen⟩ := hPasting M
  let Cₐ := max (2*C) C'
  let Cₑ := max (2*C) (C'*(M:ℝ)^2)
  have hCₐ : 0 ≤ Cₐ := (by positivity : 0 ≤ 2*C).trans (le_max_left _ _)
  have hCₑ : 0 < Cₑ := (by positivity : 0 < 2*C).trans_le (le_max_left _ _)
  refine ⟨Cₐ,Cₑ,C,hCₐ,hCₑ,hC.le,?_⟩
  have hKlim := crossover_cutoff_size_tendsto
  filter_upwards [hOpen,hKlim.eventually_ge_atTop (max 3 (u₀^2)),
    eventually_ge_atTop (1:ℕ)] with g hOpen hLarge hg
  dsimp only at hOpen ⊢
  let K : ℝ := crossoverCutoffSize g
  let H₀ := crossoverTileThreshold g
  let Y := H₀+2+capCircumference⁻¹
  let L := crossoverCapLength g
  have hK : 3 ≤ K := (le_max_left _ _).trans hLarge
  have hH : 0 ≤ H₀ := Real.rpow_nonneg
    (Real.log_nonneg (by exact_mod_cast hg)) _
  have hY : 0 ≤ Y := by
    change 0 ≤ H₀+2+capCircumference⁻¹
    linarith only [hH,inv_nonneg.mpr capCircumference_pos.le]
  intro j o
  filter_upwards [hOpen j o,ae_restrict_mem (measurableSet_positiveWaistWindow L)]
    with x hx hLength
  let N := j.val+1
  let u := Real.sqrt ((N:ℝ)+2)
  have hBand := crossover_cap_band_size j.property
  have hUpper : (N:ℝ)+2 ≤ 3*K := by
    have h : ((j.val+2:ℕ):ℝ) ≤ ((2*crossoverCutoffSize g:ℕ):ℝ) :=
      Nat.cast_le.mpr hBand.2
    push_cast at h
    dsimp [N]
    push_cast
    linarith
  have hLower : K ≤ (N:ℝ)+2 := by
    have h : (crossoverCutoffSize g:ℝ) ≤ ((j.val+2:ℕ):ℝ) :=
      Nat.cast_le.mpr hBand.1
    push_cast at h
    dsimp [N]
    push_cast
    linarith
  have hN : 2 ≤ N := by
    have hLower : 3 ≤ crossoverCutoffSize g := Nat.cast_le.mp
      (show ((3:ℕ):ℝ) ≤ (crossoverCutoffSize g:ℝ) from hK)
    dsimp [N]
    omega
  have hu : u₀ ≤ u := (Real.le_sqrt (by linarith) (by positivity)).mpr
    ((le_max_right _ _).trans (hLarge.trans hLower))
  obtain ⟨hs,realize,hm,hDom,hPaste⟩ := hx
  obtain ⟨bad,_,hBad,hTrial⟩ := hOld N hN hs hu
  refine ⟨SB,hs,W.typeData 0 (N+2) hs,F,D N hs,realize,bad,hm,hDom,?_,?_⟩
  · convert hBad using 5
    dsimp only [N]
    push_cast
    ring
  filter_upwards [hTrial,hPaste] with X hTrial hPaste
  intro hBadX
  by_contra hGood
  rcases (not_or.mp hGood) with ⟨hGoodOld,hHeight⟩
  obtain ⟨ht,v,φ,hv,_,hLip,hRange,hArea₀,hEnergy₀,hPeriod,hHigh⟩ := hTrial hGoodOld
  have hLocal := hPaste (le_of_not_gt hHeight) ht v hv φ hLip hRange hPeriod (hHigh H₀ hH)
  refine (physical_opening_accepts_larger_budgets T W Slices n o x
    ((realize ∘ (D N hs).encode) X) ?_ ?_ hLocal) hBadX
  · refine (add_le_add hArea₀ le_rfl).trans ?_
    rw [←ENNReal.ofReal_add (by positivity : 0 ≤ C*u) (mul_nonneg hC'.le (x.property 0).le)]
    apply ENNReal.ofReal_le_ofReal
    have hU : u ≤ 2*Real.sqrt K := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt (by linarith only [hK]),Real.sq_sqrt (by positivity)]
      linarith only [hK,hUpper]
    have hA₁ : C*u ≤ Cₐ*Real.sqrt K := calc
      _ ≤ C*(2*Real.sqrt K) := mul_le_mul_of_nonneg_left hU hC.le
      _ = (2*C)*Real.sqrt K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    have hA₂ : C'*x.val 0 ≤ Cₐ*L := (mul_le_mul_of_nonneg_left
      (hLength 0) hC'.le).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        ((x.property 0).le.trans (hLength 0)))
    exact (add_le_add hA₁ hA₂).trans_eq (by ring)
  · refine (add_le_add hEnergy₀ le_rfl).trans ?_
    have hu' : 1 < u := hu₀.trans_le hu
    have hlogu := Real.log_pos hu'
    rw [←ENNReal.ofReal_add (by positivity : 0 ≤ C/Real.log u)
      (by positivity : 0 ≤ C'*(M:ℝ)^2*(x.val 0)^2*Y)]
    apply ENNReal.ofReal_le_ofReal
    have hlogK : 0 < Real.log K := Real.log_pos (by linarith only [hK])
    have hLog := Real.log_le_log (by linarith only [hK] : 0 < K) hLower
    have hu2 : u^2 = (N:ℝ)+2 := Real.sq_sqrt (by positivity)
    rw [←hu2,Real.log_pow] at hLog
    norm_num at hLog
    have hE₁ : C/Real.log u ≤ Cₑ*(Real.log K)⁻¹ := by
      rw [←div_eq_mul_inv,div_le_div_iff₀ hlogu hlogK]
      calc
        _ ≤ C*(2*Real.log u) := mul_le_mul_of_nonneg_left hLog hC.le
        _ = (2*C)*Real.log u := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hlogu.le
    have hXSq : (x.val 0)^2 ≤ L^2 :=
      (sq_le_sq₀ (x.property 0).le ((x.property 0).le.trans (hLength 0))).mpr (hLength 0)
    have hE₂ : C'*(M:ℝ)^2*(x.val 0)^2*Y ≤ Cₑ*(L^2*Y) := calc
      _ ≤ C'*(M:ℝ)^2*L^2*Y := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hXSq (by positivity)) hY
      _ = (C'*(M:ℝ)^2)*(L^2*Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact (add_le_add hE₁ hE₂).trans_eq (by ring)


include Slices MI C₀ in
/-- The original finite-cubic spectral branch with the N.2 exceptional
sets and their exact rates derived on the old WP samples. Its remaining
opening hypotheses concern only the actual positive chart and extension
of an available normalized cutoff on that chart. -/
theorem original_cubic_wp_spectral_prefix_of_physical_degree_one_pasting_ae (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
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
    (hPasting : OriginalCubicNativeOpening T W Slices n F D) :
    ∃ Cₑ : ℝ, 0 < Cₑ ∧
      ∀ (r : ℕ) (J : ℕ → ℝ≥0),
        (∀ᶠ g in atTop, supercriticalScale P g (n g) * crossoverTrialThreshold capCircumference Cₑ g ≤ (J g : ℝ)) →
        Tendsto (fun g => (μ g).real {X | (readout.point g (n g) X).count
          ℝ≥0 (nnrealPrefixWindow (J g)) < r}) atTop (𝓝 0) := by
  obtain ⟨Cₐ,Cₑ,Cₙ,hA,hE,hN,hPhysical⟩ := original_cubic_physical_opening_chart_of_native
    T W Slices MI n F D hChoquet₀ hMin hHess hBow hArea hHeat hBishop hCap hResistance hBC hPasting
  refine ⟨Cₑ,hE,?_⟩
  exact original_cubic_wp_spectral_prefix_of_physical_degree_one_chart_ae
    T W hG readout Slices MI C₀ n β hn c hcubic₀ hcubic hLabels
    capCircumference Cₐ Cₑ Cₙ capCircumference_pos hA hE hN hChoquet hPhysical

end WP.V5.DenseCapCount
