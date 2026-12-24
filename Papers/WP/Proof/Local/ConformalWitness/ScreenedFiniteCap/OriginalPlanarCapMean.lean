import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPlanarCapFibres
import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.AreaRootScreen
import Papers.WP.Proof.Local.QuotientMassTransport.Conjugacy
import Papers.WP.Proof.Geometry.ProperMeasuredZero.Restrictions

/-! The original fixed-type WP screen mean uses the one-waist
cut catalogue and physical area of its root fibres. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal BigOperators Classical
universe v w z

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.BorderedSource
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls WP.V5.MeasuredGeometry
open WP.V5.Local.ParabolicMean WP.RandomGeometry WP.V5.AnnularMean
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.RawFibre
open WP.V5.Local.FrameRight WP.V5.Local.TupleIntegral WP.V5.Local.QuotientMassTransport

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)

/-- The point carried by a sampled original frame has the same physical
closed rooted ball as its actual re-rooted deck group. -/
theorem quotientBallAt_frameBase_eq (C : QuotientClassicalGeometry) (Γ : SurfaceGroup)
    (f : FrameBundle Γ) (r : ℝ≥0) :
    quotientBallAt C Γ (frameBase Γ f) r = quotientBall C (readFrameSurface Γ f) r := by
  obtain ⟨g,rfl⟩ := (Quotient.mk_surjective : Function.Surjective (frameProjection Γ)) f
  change quotientBallAt C Γ (projection Γ (g • UpperHalfPlane.I)) r =
    quotientBallAt C (reframedSurface Γ g) (root (reframedSurface Γ g)) r
  let _ := metricSpaceFromSpecification Γ (C.geometry Γ)
  let _ := metricSpaceFromSpecification (reframedSurface Γ g) (C.geometry _)
  let e : OrbitSurface Γ ≃ᵢ OrbitSurface (reframedSurface Γ g) :=
    { reframePointEquiv Γ g with isometry_toFun := reframePointEquiv_isometry C Γ g }
  have hRoot : e (projection Γ (g • UpperHalfPlane.I)) = root (reframedSurface Γ g) := by
    change reframePointEquiv Γ g (projection Γ (g • UpperHalfPlane.I)) =
      projection (reframedSurface Γ g) UpperHalfPlane.I
    rw [reframePointEquiv_projection,inv_smul_smul]
  have hm : RootedMeasuredIsometry
      (quotientPointedAt C Γ (projection Γ (g • UpperHalfPlane.I))).toPointedMeasured
      (quotientPointedAt C (reframedSurface Γ g) (root (reframedSurface Γ g))).toPointedMeasured :=
    ⟨e,hRoot,(reframePointEquiv_measurePreserving C Γ g).map_eq⟩
  exact Quot.sound (r := fun X Y : CompactPointedMeasured =>
    RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) (WP.V5.MeasuredGeometry.ProperZero.measured_closedBall hm r)

private theorem originalPlanarCapWindow_card {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (j : ℕ) (L : ℝ) :
    (Fintype.card (OriginalPlanarCapWindow A hc W0 hs X j L) : ℝ) =
      actualWaistClassSum A hc W0 hs (planarClass (j+2)) L (fun _ => 1) X := by
  classical
  unfold actualWaistClassSum
  simp only [OriginalPlanarCapWindow,Fintype.card_subtype]
  rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  simp

include MI S in
/-- The original finite WP count is bounded by the exact area-weighted
physical one-waist intensity. A retained screen only needs to be
dominated by its open unscreened root fibres. -/
theorem actual_wp_planar_cap_screen_mean_le
    (C : QuotientClassicalGeometry) {g n : ℕ} (hs : WP.Stable g n) (hg : 3 ≤ g)
    (j : ℕ) (L : ℝ) (r : ℝ≥0)
    (hA : 2 * ENNReal.ofReal (localFiniteCapArea j) <
      ENNReal.ofReal (physicalArea g n))
    (N : CompactGHP → ℕ) (hN : Measurable N)
    (hCount : ∀ X (q : OrbitSurface (SB.group g n hs X)),
      (N (quotientBallAt C (SB.group g n hs X) q r) : ℝ≥0∞) ≤
        ∑' s : OriginalPlanarCapWindow A hc W0 hs X j L,
          (originalPlanarCapFibre A hc W0 hs X j L s).indicator (fun _ => (1 : ℝ≥0∞)) q) :
    (∫⁻ ball, (N ball : ℝ≥0∞) ∂wpBallLaw SB C g n hs r) ≤
      ENNReal.ofReal (localFiniteCapArea j *
        ((∫ X : G.Moduli g n (fun _ => 0), (H.planarCount X (j+2) L : ℝ) ∂wpProbability G g n) /
          physicalArea g n)) := by
  classical
  let a := ENNReal.ofReal (localFiniteCapArea j)
  let A₀ := ENNReal.ofReal (physicalArea g n)
  let U := actualWaistClassSum A hc W0 hs (planarClass (j+2)) L (fun _ => (1 : ℝ))
  let Core (X : G.Moduli g n (fun _ => 0)) := originalPlanarCapFibre A hc W0 hs X j L
  have hN' : Measurable (fun b => (N b : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp hN
  have ha : 0 ≤ localFiniteCapArea j := by unfold localFiniteCapArea; positivity
  have hAtop : A₀⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (by simp [A₀,ENNReal.ofReal_eq_zero,(physicalArea_pos g n hs).not_ge])
  have hFirst : (∫⁻ ball, (N ball : ℝ≥0∞) ∂wpBallLaw SB C g n hs r) ≤
      A₀⁻¹ * ∫⁻ X, ∑' s, area (SB.group g n hs X) (Core X s) ∂wpProbability G g n := by
    rw [wpBallLaw,Measure.lintegral_bind
      (measurable_sourceBallLaw_proved SB C g n hs r).aemeasurable hN'.aemeasurable,
      ← lintegral_const_mul' _ _ hAtop]
    apply lintegral_mono
    intro X
    change (∫⁻ ball, (N ball : ℝ≥0∞) ∂sourceBallLaw SB C g n hs X r) ≤
      A₀⁻¹ * ∑' c, area (SB.group g n hs X) (Core X c)
    rw [sourceBallLaw_eq_surfaceBallLaw,surfaceBallLaw_eq_areaRoot,
      lintegral_map hN' (measurable_quotientBallAt_proved C (SB.cofiniteGroup g n hs X).val r)]
    change (∫⁻ q, (N (quotientBallAt C (SB.group g n hs X) q r) : ℝ≥0∞)
        ∂WP.V5.Local.Representation.areaRootLaw (SB.group g n hs X)) ≤ _
    rw [WP.V5.Local.Representation.areaRootLaw,lintegral_smul_measure,smul_eq_mul]
    rw [SB.actualArea]
    apply mul_le_mul_of_nonneg_left _ zero_le
    calc
      _ ≤ ∫⁻ q, ∑' s, (Core X s).indicator (fun _ => (1 : ℝ≥0∞)) q ∂area (SB.group g n hs X) :=
        lintegral_mono (hCount X)
      _ = _ := by
        rw [lintegral_tsum (fun s => ((measurable_const : Measurable (fun _ => (1 : ℝ≥0∞))).indicator
          (isOpen_originalPlanarCapFibre A hc W0 hs X j L s).measurableSet).aemeasurable)]
        simp only [lintegral_indicator_fun_one,
          (isOpen_originalPlanarCapFibre A hc W0 hs X j L _).measurableSet,Core]
  have hTotal (X : G.Moduli g n (fun _ => 0)) :
      (∑' s, area (SB.group g n hs X) (Core X s)) ≤ a * ENNReal.ofReal (U X) := by
    dsimp only [U]
    rw [← originalPlanarCapWindow_card W0 hs X j L,ENNReal.ofReal_natCast,tsum_fintype]
    calc
      _ ≤ ∑ _s : OriginalPlanarCapWindow A hc W0 hs X j L, a := by
        apply Finset.sum_le_sum
        intro s _
        apply originalPlanarCapFibre_area_le A hc W0 hs X C
        simpa only [SB.actualArea, localFiniteCapArea,physicalArea] using hA
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  have hMean := original_planar_class_mean_le A hc T MI W0 S hs hg (j+2) L
  have hU₀ (X : G.Moduli g n (fun _ => 0)) : 0 ≤ U X := by
    dsimp only [U]
    rw [← originalPlanarCapWindow_card W0 hs X j L]
    positivity
  calc
    _ ≤ A₀⁻¹ * (∫⁻ X, a * ENNReal.ofReal (U X) ∂wpProbability G g n) :=
      hFirst.trans (mul_le_mul_of_nonneg_left (lintegral_mono hTotal) zero_le)
    _ = ENNReal.ofReal (localFiniteCapArea j *
        ((∫ X, U X ∂wpProbability G g n) / physicalArea g n)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul ha,ENNReal.ofReal_div_of_pos (physicalArea_pos g n hs),
        ofReal_integral_eq_lintegral_ofReal hMean.1 (Eventually.of_forall hU₀),div_eq_mul_inv]
      exact mul_left_comm A₀⁻¹ a _ |>.trans (congrArg (a * ·) (mul_comm _ _))
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMean.2 (physicalArea_pos g n hs).le) ha)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
