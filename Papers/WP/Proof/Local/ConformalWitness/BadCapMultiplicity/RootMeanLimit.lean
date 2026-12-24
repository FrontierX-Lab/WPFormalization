import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.AreaRootScreen
import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.ScreenTV
import Papers.WP.Proof.Local.ConformalWitness.BadCapAnchor.Multiplicity
import Papers.WP.Proof.Local.Targets.WPBallSampling
import Papers.WP.Proof.Local.ParabolicMean.Source

/-! The bounded-screen TV transfer and countable exhaustion in (X.3).
Constructing the actual Borel screens and proving that they exhaust the
native cap catalogue remain separate geometric obligations. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology UpperHalfPlane
universe v w z

namespace WP.V5.Local.ConformalWitness.BadCapMultiplicity

open WP.External WP.External.HyperbolicPacking WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.Factorial WP.V5.Local.AreaRootedBalls WP.V5.MeasuredGeometry
open WP.V5.Local.ParabolicMean WP.V5.Local.ConformalWitness.BadCapAnchor

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G}
    {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

/-- The fixed physical cutoff on the prelimit WP count gives the same
bound on each screened expectation in the actual limiting ball law. -/
theorem actual_fixed_screen_mean_le_of_ball_tv (B : SourceBundle A hcomplete)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsFiniteMeasure η]
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (j : ℕ) (R : ℝ) (hR : 0 ≤ R) (r : ℝ≥0)
    (N : CompactGHP → ℕ) (hN : Measurable N) (K : ℕ) (hK : ∀ q, N q ≤ K)
    (hTV : Tendsto (fun m => totalVariationDistance
      (wpBallLaw B C (gs m) (ns m) (hs m) r) (η.map (fun Γ => quotientBall C Γ r)))
      atTop (𝓝 0))
    (hPre : ∀ᶠ m in atTop,
      (∫⁻ q, (N q : ℝ≥0∞) ∂wpBallLaw B C (gs m) (ns m) (hs m) r) ≤
        ENNReal.ofReal (localFiniteCapArea j *
          ((∫ X : G.Moduli (gs m) (ns m) (fun _ => 0), (H.planarCount X (j + 2) R : ℝ)
            ∂wpProbability G (gs m) (ns m)) / physicalArea (gs m) (ns m)))) :
    (∫⁻ Γ, (N (quotientBall C Γ r) : ℝ≥0∞) ∂η) ≤
      ENNReal.ofReal (localFiniteCapArea j * ∫ L in 0..R, localCapWaistDensity P G lam j L) := by
  let ν (m : ℕ) := wpBallLaw B C (gs m) (ns m) (hs m) r
  let μ := η.map (fun Γ => quotientBall C Γ r)
  let hm (m : ℕ) : IsProbabilityMeasure (ν m) := by
    let := source_wp_probability (G := G) (gs m) (ns m) (hs m)
    constructor
    unfold ν wpBallLaw
    rw [Measure.bind_apply MeasurableSet.univ
      (measurable_sourceBallLaw_proved B C (gs m) (ns m) (hs m) r).aemeasurable]
    simp only [(sourceBallLaw_isProbability B C (gs m) (ns m) (hs m) _ r).measure_univ,
      lintegral_const, measure_univ, mul_one]
  let _ (m : ℕ) : IsFiniteMeasure (ν m) := ⟨by rw [(hm m).measure_univ]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map η (fun Γ => quotientBall C Γ r)
  have hLeft := bounded_count_mean_tendsto_of_totalVariation N hN K hK μ ν hTV
  have hRight := (actual_fixed_cap_waist_count_mean_tendsto P G H T MI gs ns hs hg
    lam hlam hd j R hR).const_mul (localFiniteCapArea j)
  have hRight' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hRight
  have hLim := le_of_tendsto_of_tendsto hLeft hRight' hPre
  change (∫⁻ q, (N q : ℝ≥0∞) ∂η.map (fun Γ => quotientBall C Γ r)) ≤ _ at hLim
  have hN' : Measurable (fun q : CompactGHP => (N q : ℝ≥0∞)) :=
    (measurable_of_countable fun n : ℕ => (n : ℝ≥0∞)).comp hN
  rw [lintegral_map (μ := η) hN' (measurable_quotientBall C r)] at hLim
  exact hLim

open WP.V5.CoefficientsVolume.PlanarCap

private theorem local_cap_waist_density_nonneg
    (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{0,v} P) (lam : ℝ) (hlam : 0 < lam)
    (j : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    0 ≤ localCapWaistDensity P G lam j L := by
  have hx : 0 < localX lam := by
    have h := (WP.Analysis.physicalDensitySaddle_spec (lam / 2) (by positivity)).1.1
    rwa [show 2 * (lam / 2) = lam by ring] at h
  have hm : 0 ≤ lam / (areaDensity lam * localP * localX lam) :=
    (div_pos hlam (mul_pos (mul_pos (by unfold areaDensity; positivity)
      (by unfold localP; positivity)) hx)).le
  have hb : 0 ≤ boundaryProfile lam L := (WP.boundaryFactor_pos (WP.densityY lam) L).le
  unfold localCapWaistDensity
  exact mul_nonneg (mul_nonneg (mul_nonneg hm hL) hb)
    (mul_nonneg (cap_coefficient_nonneg P G L j) (pow_nonneg hx.le _))

/-- The countable sum of limiting root screen counts has finite mean.
Monotonicity is needed only on almost every group of the limiting law. -/
theorem actual_bad_cap_screen_root_mean_le
    (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{0,v} P)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup)
    (lam : ℝ) (hlam : 0 < lam) (h : ℝ) (hh : 0 < h)
    (hH : h ≤ capSubcriticalExponent lam / (4 * Real.pi))
    (r : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ → CompactGHP → ℕ)
    (hN : ∀ j i, Measurable (N j i))
    (hMono : ∀ᵐ Γ ∂η, ∀ j, Monotone (fun i => (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞)))
    (hMean : ∀ j i, (∫⁻ Γ, (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞) ∂η) ≤
      ENNReal.ofReal (localFiniteCapArea j *
        ∫ L in 0..(h * localFiniteCapArea j), localCapWaistDensity P G lam j L)) :
    let f (j : ℕ) := localFiniteCapArea j *
      ∫ L in 0..(h * localFiniteCapArea j), localCapWaistDensity P G lam j L
    let S := ∫⁻ Γ, ∑' j, ⨆ i, (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞) ∂η
    S ≤ ENNReal.ofReal (∑' j, f j) ∧ S < ⊤ := by
  let f (j : ℕ) := localFiniteCapArea j *
    ∫ L in 0..(h * localFiniteCapArea j), localCapWaistDensity P G lam j L
  let q (j i : ℕ) (Γ : SurfaceGroup) := (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞)
  have hq (j i : ℕ) : Measurable (q j i) :=
    ((measurable_of_countable fun n : ℕ => (n : ℝ≥0∞)).comp (hN j i)).comp
      (measurable_quotientBall C (r j i))
  obtain ⟨K, _, hBound⟩ := actual_bad_cap_integrated_density_tail P G lam hlam
  have hf : Summable f := (hBound h hh hH).1
  have hf₀ (j : ℕ) : 0 ≤ f j := by
    have hA : 0 ≤ localFiniteCapArea j := by unfold localFiniteCapArea; positivity
    exact mul_nonneg hA (intervalIntegral.integral_nonneg (mul_nonneg hh.le hA)
      (fun L hL => local_cap_waist_density_nonneg P G lam hlam j L hL.1))
  have hb : (∫⁻ Γ, ∑' j, ⨆ i, q j i Γ ∂η) ≤ ENNReal.ofReal (∑' j, f j) := by
    calc
      _ = ∑' j, ⨆ i, ∫⁻ Γ, q j i Γ ∂η := by
        rw [lintegral_tsum (fun j => (Measurable.iSup (hq j)).aemeasurable)]
        apply tsum_congr
        intro j
        exact lintegral_iSup' (fun i => (hq j i).aemeasurable) ((ae_all_iff.mp hMono) j)
      _ ≤ ∑' j, ENNReal.ofReal (f j) :=
        ENNReal.tsum_le_tsum (fun j => iSup_le (hMean j))
      _ = _ := (ENNReal.ofReal_tsum_of_nonneg hf₀ hf).symm
  exact ⟨hb, hb.trans_lt ENNReal.ofReal_lt_top⟩

/-- The exact first line of (X.3) after supplying the actual bounded
Borel screen exhaustion. Countable monotone limits include overlaps with
their full multiplicity. The last inequality records finite mean. -/
theorem actual_bad_cap_root_mean_le_of_screen_exhaustion
    (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{0,v} P)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup)
    (lam : ℝ) (hlam : 0 < lam) (h : ℝ) (hh : 0 < h)
    (hH : h ≤ capSubcriticalExponent lam / (4 * Real.pi))
    (Caps : ∀ Γ : SurfaceGroup, Set (Set (OrbitSurface Γ)))
    (r : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ → CompactGHP → ℕ)
    (hN : ∀ j i, Measurable (N j i))
    (hMono : ∀ Γ j, Monotone (fun i => (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞)))
    (hExhaust : ∀ Γ, capMultiplicity Γ (Caps Γ) (root Γ) =
      ∑' j, ⨆ i, (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞))
    (hMean : ∀ j i, (∫⁻ Γ, (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞) ∂η) ≤
      ENNReal.ofReal (localFiniteCapArea j *
        ∫ L in 0..(h * localFiniteCapArea j), localCapWaistDensity P G lam j L)) :
    let f (j : ℕ) := localFiniteCapArea j *
      ∫ L in 0..(h * localFiniteCapArea j), localCapWaistDensity P G lam j L
    (∫⁻ Γ, capMultiplicity Γ (Caps Γ) (root Γ) ∂η) ≤ ENNReal.ofReal (∑' j, f j) ∧
      (∫⁻ Γ, capMultiplicity Γ (Caps Γ) (root Γ) ∂η) < ⊤ := by
  simp_rw [hExhaust]
  exact actual_bad_cap_screen_root_mean_le P G C η lam hlam h hh hH r N hN
    (Filter.Eventually.of_forall hMono) hMean

end WP.V5.Local.ConformalWitness.BadCapMultiplicity
