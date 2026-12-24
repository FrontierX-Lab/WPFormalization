import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalScreenedCapIntensityEquality

/-! The compact marked intensity limit for the paper's actual original
area-rooted count, with the same normalizations on all finite sources. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set MeasureTheory Filter
open scoped MatrixGroups ENNReal Topology
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.RawFibre
open WP.V5.Local.SurfaceRooting WP.V5.Local.ParabolicMean

set_option maxHeartbeats 1500000 in
-- The finite-genus equality and the limit share the same screened measures.
open scoped Classical in
/-- The actual original WP-rooted expectation converges to the compact
X.2 intensity tested by the screened cap area. -/
theorem actual_wp_native_screened_expectation_marked_tendsto
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
    (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
    (S : ClassicalBorderedSlices W) (j : ℕ) (hCap : WP.Stable 0 (j + 3))
    (Jcap : JointBorderedTypeSource (S.typeSource 0 (j + 3) hCap) (oneWaistFace (j + 2)))
    (σ : Set (TotalModuli (W.typeData 0 (j + 3) hCap).referencePeripheral (oneWaistFace (j + 2))))
    (hσ : MeasurableSet σ) {m : ℕ}
    (b : Fin m → Deck (W.typeData 0 (j + 3) hCap).reference.val)
    (hb : Subgroup.closure (range b) = ⊤)
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 lam))
    (d L t : ℝ) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    let ref := (W.typeData 0 (j + 3) hCap).referencePeripheral
    let accepts := fun p : WaistSideRoot =>
      groupInIntrinsicFrickeScreen ref (oneWaistFace (j + 2)) σ (waistSideGroup p) ∧
        ¬waistSideDeepCusp p t
    Tendsto (fun i => (∫⁻ Γ, nativeOpenCapRootCount accepts j d L Γ
      ∂surfaceRootedWPLaw SB (gs i) (ns i) (hs i)).toReal) atTop
      (𝓝 (originalCapMarkedIntegral Jcap L (localCapWaistDensity P G lam j)
        (originalScreenedCapMarkTest (W.typeData 0 (j + 3) hCap) σ d L t)).toReal) := by
  dsimp only
  apply (actual_x2_screened_marked_intensity_tendsto (W.typeData 0 (j + 3) hCap) σ Jcap
    hσ b hb gs ns hs hg lam hlam hd d L t hL).congr'
  filter_upwards [(tendsto_atTop.1 hg) (j + 3),
    (tendsto_order.1 hd).1 (lam/2) (by linarith)] with i hGenus hDensity
  have hn : 1 ≤ ns i := by
    by_contra! hn
    have hz : ns i = 0 := by omega
    simp only [hz, Nat.cast_zero, zero_div] at hDensity
    linarith
  have hvol := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G (gs i) (ns i) (hs i) hn
  rw [WP.Geometry.cuspVolume_eq_volumeModel P G (gs i) (ns i) (hs i)] at hvol
  have hArea :
      2 * ENNReal.ofReal (localFiniteCapArea j) < ENNReal.ofReal (physicalArea (gs i) (ns i)) := by
    have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [← hTwo, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ))]
    apply (ENNReal.ofReal_lt_ofReal_iff (physicalArea_pos _ _ (hs i))).mpr
    unfold localFiniteCapArea physicalArea
    have hG : (j : ℝ) + 3 ≤ (gs i : ℝ) := by exact_mod_cast hGenus
    have hN : 0 ≤ (ns i : ℝ) := by positivity
    nlinarith only [Real.pi_pos, hN, hG,
      mul_pos Real.pi_pos (show 0 < 2*(gs i : ℝ)-2 + (ns i : ℝ)-2*((j : ℝ) + 1) by linarith)]
  exact congrArg ENNReal.toReal
    (actual_wp_native_screened_expectation_eq_marked_integral A hc W S (hs i)
      j hCap Jcap σ (by omega) hvol d L t ht hArea hσ b hb).symm

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
