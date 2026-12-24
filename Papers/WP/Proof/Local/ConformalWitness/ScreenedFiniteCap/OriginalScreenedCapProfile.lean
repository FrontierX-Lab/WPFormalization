import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalIntrinsicCapTest

/-! The exact screened profile in (X.2) on the original normalized
conditional cap law. The depth score is the actual retained cap area. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option warningAsError true
open Set MeasureTheory Filter
open scoped ENNReal Topology
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Joint WP.V5.Local.FN WP.V5.ActualCutFibres WP.V5.ActualSupportRegularity
open WP.V5.GenuineChildCut
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.OuterAssembly

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  {j : ℕ} {hsCap : WP.Stable 0 (j + 3)}
  (R : ClassicalWPTypeSource SB 0 (j + 3) hsCap) {D : ClassicalBorderedTypeSource R}
  (σ : Set (TotalModuli R.referencePeripheral (oneWaistFace (j + 2))))

local notation "Marks" => TotalModuli R.referencePeripheral (oneWaistFace (j + 2))

/-- The width-window and effective intrinsic Fricke mask, weighted by the
physical area retained below the standard unit-cusp depth. -/
def originalScreenedCapMarkTest (d L t : ℝ) : PositiveLengths 1 × Marks → ℝ≥0∞ :=
  {q : PositiveLengths 1 × Marks |
    q.1.val 0 ∈ Icc d L ∧
      totalModuliScalar R.referencePeripheral (offIntrinsicFrickeScreen R.referencePeripheral σ)
        (offIntrinsicFrickeScreen_conjugate R.referencePeripheral σ)
        (oneWaistFace (j + 2)) q.2 = 0}.indicator
    (fun _ => ENNReal.ofReal (localFiniteCapArea j) -
      ENNReal.ofReal (((j : ℝ) + 2) * Real.exp (-t)))

/-- The actual compact marked profile converges with the original
waist-density limit and the very same normalized fixed-length WP law. -/
theorem actual_x2_screened_marked_intensity_tendsto
    (capKernel : JointBorderedTypeSource D (oneWaistFace (j + 2))) (hσ : MeasurableSet σ)
    {k : ℕ} (b : Fin k → Deck R.reference.val) (hb : Subgroup.closure (range b) = ⊤)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (d L t : ℝ) (hL : 0 ≤ L) :
    let f := originalScreenedCapMarkTest R σ d L t
    Tendsto (fun m => (originalCapMarkedIntegral capKernel L
      (prelimitCapWaistDensity P (gs m) (ns m) (j + 2)) f).toReal) atTop
      (𝓝 (originalCapMarkedIntegral capKernel L (localCapWaistDensity P G lam j) f).toReal) := by
  let f := originalScreenedCapMarkTest R σ d L t
  let B := ENNReal.ofReal (localFiniteCapArea j)
  let M := B.toReal * (orderedLengthMeasure 1 L univ).toReal
  have hB : B ≠ ⊤ := ENNReal.ofReal_ne_top
  have hM : 0 ≤ M := by positivity
  have hPos : Measurable (fun x : PositiveLengths 1 × Marks => x.1.val 0) :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp measurable_fst)
  have hOff := totalScalar_measurable_of_quotient_borel R.referencePeripheral
    (offIntrinsicFrickeScreen R.referencePeripheral σ)
    (offIntrinsicFrickeScreen_conjugate R.referencePeripheral σ)
    (measurable_offIntrinsicFrickeScreen R.referencePeripheral σ b hb hσ) (oneWaistFace (j + 2))
    (totalQuotientBorel_of_classical R.referencePeripheral (oneWaistFace (j + 2)))
  have hMeas : Measurable f := by
    apply measurable_const.indicator
    exact (measurableSet_Icc.preimage hPos).inter
      ((measurableSet_singleton (0 : ℝ≥0∞)).preimage (hOff.comp measurable_snd))
  have hBound (q : PositiveLengths 1 × Marks) : f q ≤ B := by
    unfold f originalScreenedCapMarkTest Set.indicator
    split_ifs
    · exact tsub_le_self
    · exact zero_le
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (M+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [actual_fixed_cap_marked_intensity_uniform capKernel gs ns hs hg lam hlam hd
    L hL B hB δ hδ] with m h
  rw [Real.dist_eq]
  calc
    _ ≤ δ * M := by simpa only [M,mul_assoc] using h f hMeas hBound
    _ < ε := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hε])

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
