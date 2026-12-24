import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalDepthCapFrames
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPlanarCapMean
import Papers.WP.Proof.Local.FrameRight.SurfaceLaw
import Papers.WP.Proof.Local.Joint.FrameBase

/-! The original WP area-angle expectation of the actual depth omission. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped Classical BigOperators ENNReal MatrixGroups UpperHalfPlane
universe v w z

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.SurfaceRooting WP.V5.Local.FrameRight WP.V5.Local.TupleIntegral
open WP.V5.Local.ParabolicMean WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.AnnularMean WP.V5.RawFibre WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}

private theorem actual_original_depth_cap_window_card (W : ClassicalWPSource SB)
    {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) (j : ℕ) (L : ℝ) :
    (Fintype.card (OriginalPlanarCapWindow A hc W hs X j L) : ℝ) =
      actualWaistClassSum A hc W hs (planarClass (j+2)) L (fun _ => 1) X := by
  unfold actualWaistClassSum
  simp only [OriginalPlanarCapWindow,Fintype.card_subtype]
  rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  simp

/-- The actual omitted-cusp count is bounded by the printed physical tail
area times the original finite planar waist mean per unit original area. -/
theorem actual_wp_native_root_depth_mean_le
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (W : ClassicalWPSource SB) (S : ClassicalBorderedSlices W)
    {g n : ℕ} (hs : WP.Stable g n) (hg : 3 ≤ g) (j : ℕ) (d L t : ℝ)
    (hBig : 2*ENNReal.ofReal (localFiniteCapArea j) < ENNReal.ofReal (physicalArea g n))
    (ht : Real.arsinh (Real.exp (-t) / 2) ≤ 1 / 4) :
    (∫⁻ Γ, nativeOpenCapRootCount (fun p => waistSideDeepCusp p t) j d L Γ
        ∂surfaceRootedWPLaw SB g n hs) ≤
      ENNReal.ofReal ((((j : ℝ)+2) * Real.exp (-t)) *
        ((∫ X : G.Moduli g n (fun _ => 0), (H.planarCount X (j+2) L : ℝ) ∂wpProbability G g n) /
          physicalArea g n)) := by
  let U := actualWaistClassSum A hc W hs (planarClass (j+2)) L (fun _ => (1 : ℝ))
  let N := nativeOpenCapRootCount (fun p => waistSideDeepCusp p t) j d L
  let a := ENNReal.ofReal (physicalArea g n)
  let G₀ := ((j : ℝ)+2) * Real.exp (-t)
  let b := ENNReal.ofReal G₀
  have ha : a⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (physicalArea_pos g n hs))
  have hN : Measurable N := measurable_nativeOpenCapRootCount _
    (measurableSet_waistSideDeepCusp.preimage (measurable_id.prodMk (measurable_const (a := t)))) j d L
  have hMean (X : G.Moduli g n (fun _ => 0)) :
      (∫⁻ Δ, N Δ ∂surfaceFrameLaw (SB.cofiniteGroup g n hs X)) ≤
        a⁻¹ * (b * ENNReal.ofReal (U X)) := by
    let Γ := SB.group g n hs X
    let V := OriginalPlanarCapWindow A hc W hs X j L
    let D (s : V) := originalWpCapDepthFibre A hc W hs X j L t s
    let A₀ (q : OrbitSurface Γ) := ∑' s : V, (D s).indicator (fun _ => (1 : ℝ≥0∞)) q
    have hD (s : V) : MeasurableSet (D s) := measurableSet_originalWpCapDepthFibre A hc W hs X j L t s
    have hI (s : V) : Measurable ((D s).indicator fun _ : OrbitSurface Γ => (1 : ℝ≥0∞)) :=
      measurable_const.indicator (hD s)
    have hA : Measurable A₀ := Measurable.tsum hI
    rw [surfaceFrameLaw_eq_frame_read]
    change (∫⁻ Δ, N Δ ∂(normalizedFrameMeasure Γ).map (readFrameSurface Γ)) ≤ _
    rw [lintegral_map hN (measurable_readFrameSurface Γ)]
    calc
      _ ≤ ∫⁻ f, A₀ (frameBase Γ f) ∂normalizedFrameMeasure Γ :=
        lintegral_mono (actual_wp_frame_depth_root_count_le A hc W hs X j d L t)
      _ = ∫⁻ q, A₀ q ∂WP.V5.Local.Representation.areaRootLaw Γ := by
        rw [←frameBase_map_normalized,lintegral_map hA (measurable_frameBase Γ)]
      _ = a⁻¹ * ∑' s : V, area Γ (D s) := by
        rw [WP.V5.Local.Representation.areaRootLaw,lintegral_smul_measure,smul_eq_mul,SB.actualArea]
        congr 1
        dsimp only [A₀]
        rw [lintegral_tsum (fun s => (hI s).aemeasurable)]
        exact tsum_congr (fun s => lintegral_indicator_fun_one (hD s))
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ zero_le
        rw [show U X = (Fintype.card V : ℝ) from (actual_original_depth_cap_window_card W hs X j L).symm,
          ENNReal.ofReal_natCast,tsum_fintype]
        calc
          _ ≤ ∑ _s : V, b := Finset.sum_le_sum (fun s _ =>
            originalWpCapDepthFibre_area_le A hc W hs X j L t s hBig ht)
          _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hU := original_planar_class_mean_le A hc T MI W S hs hg (j+2) L
  have hU₀ (X : G.Moduli g n (fun _ => 0)) : 0 ≤ U X := by
    rw [show U X = (Fintype.card (OriginalPlanarCapWindow A hc W hs X j L) : ℝ) from
      (actual_original_depth_cap_window_card W hs X j L).symm]
    positivity
  rw [surfaceRootedWPLaw,Measure.lintegral_bind
    (measurable_sourceSurfaceLaw SB g n hs).aemeasurable hN.aemeasurable]
  calc
    _ ≤ ∫⁻ X, a⁻¹ * (b * ENNReal.ofReal (U X)) ∂wpProbability G g n := lintegral_mono hMean
    _ = ENNReal.ofReal (G₀ * ((∫ X, U X ∂wpProbability G g n) / physicalArea g n)) := by
      have hb₀ : 0 ≤ G₀ := by dsimp [G₀]; positivity
      have hb₁ : b ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [lintegral_const_mul' _ _ ha,lintegral_const_mul' _ _ hb₁,
        ENNReal.ofReal_mul hb₀,
        ENNReal.ofReal_div_of_pos (physicalArea_pos g n hs),
        ofReal_integral_eq_lintegral_ofReal hU.1 (Filter.Eventually.of_forall hU₀),div_eq_mul_inv]
      ac_rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hU.2 (physicalArea_pos g n hs).le) (by dsimp [G₀]; positivity))

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
