import Papers.WP.Proof.Local.ConformalWitness.CovolumeWindows.LowCovolume
import Papers.WP.Proof.External.FiniteAreaFuchsianFiniteGeneration
import Papers.WP.Proof.Local.SurfaceRooting.SourceLaw
import Papers.WP.Proof.Local.FrameConjugacy.Measure

noncomputable section
open Set MeasureTheory Filter Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.CovolumeWindows

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.SurfaceRooting WP.V5.Local.Joint WP.V5.Local.Factorial
open WP.V5.Local.WindowGroup WP.External WP.External.HyperbolicPacking

/-- Whole actual area, including infinite area, is unchanged by a genuine
conjugation. The existing ACTUAL frame-Haar producer supplies the measure map. -/
theorem actual_area_conjugacy (Gamma Delta : SurfaceGroup) (q : PSL2)
    (hgroup : Gamma.val.group.map (MulAut.conj q).toMonoidHom = Delta.val.group) :
    area Gamma univ = area Delta univ := by
  have h := (FrameConjugacy.actual_frameMap_measurePreserving Gamma Delta q hgroup).measure_preimage
    (s := univ) MeasurableSet.univ
  simpa only [preimage_univ, frameMeasure_univ] using h

theorem actual_area_reframe (Gamma : SurfaceGroup) (h : PSL2) :
    area (reframedSurface Gamma h) univ = area Gamma univ := by
  apply (actual_area_conjugacy Gamma (reframedSurface Gamma h) h⁻¹ ?_).symm
  ext a
  constructor
  · rintro ⟨g, hg, he⟩
    apply (mem_reframedSurface Gamma h a).mpr
    have ha : h * a * h⁻¹ = g := by
      rw [← he]
      change h * (h⁻¹ * g * (h⁻¹)⁻¹) * h⁻¹ = g
      group
    exact ha.symm ▸ hg
  · intro ha
    refine ⟨h * a * h⁻¹, ha, ?_⟩
    change h⁻¹ * (h * a * h⁻¹) * (h⁻¹)⁻¹ = a
    group

/-- Sampling the original uniform area/angle changes no actual total area. -/
theorem surfaceFrameLaw_low_area_zero (Gamma : CofiniteSurfaceGroup) (M : ℝ≥0∞)
    (hM : M < area Gamma.val univ) :
    surfaceFrameLaw Gamma {Delta | area Delta univ ≤ M} = 0 := by
  have hs : MeasurableSet {Delta : SurfaceGroup | area Delta univ ≤ M} :=
    measurableSet_le SamplingFamily.measurable_areaMass measurable_const
  rw [surfaceFrameLaw, Measure.smul_apply,
    Measure.map_apply (measurable_fixed_coordinateSurface Gamma.val) hs]
  have he : (fun p : ℍ × ℝ => reframedSurface Gamma.val (modelFrame p)) ⁻¹'
      {Delta | area Delta univ ≤ M} = ∅ := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, actual_area_reframe, mem_empty_iff_false, iff_false]
    exact not_le_of_gt hM
  rw [he, measure_empty, smul_zero]

universe u v w
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hcomplete : CompleteAmbient A}

/-- The SAME original WP/area-rooted law has exactly the original source
Gauss--Bonnet area. No independent source measure or area model is chosen. -/
theorem surfaceRootedWPLaw_low_area_zero (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) (M : ℝ≥0∞)
    (hM : M < ENNReal.ofReal (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ)))) :
    surfaceRootedWPLaw B g n hs {Gamma | area Gamma univ ≤ M} = 0 := by
  have hset : MeasurableSet {Gamma : SurfaceGroup | area Gamma univ ≤ M} :=
    measurableSet_le SamplingFamily.measurable_areaMass measurable_const
  rw [surfaceRootedWPLaw, Measure.bind_apply hset
    (measurable_sourceSurfaceLaw B g n hs).aemeasurable]
  have hz (X : G.Moduli g n (fun _ => 0)) :
      surfaceFrameLaw (B.cofiniteGroup g n hs X) {Gamma | area Gamma univ ≤ M} = 0 := by
    apply surfaceFrameLaw_low_area_zero
    change M < area (B.group g n hs X) univ
    rw [B.actualArea]
    exact hM
  simp only [hz, lintegral_zero]

/-- Actual source area escapes every finite bound as the ORIGINAL genus
diverges, independently of any assumed area-escape field or cusp density. -/
theorem source_area_escape (B : SourceBundle A hcomplete) (g n : ℕ → ℕ)
    (hs : ∀ k, WP.Stable (g k) (n k)) (hg : Tendsto g atTop atTop) :
    ∀ M : ℕ, ∀ᶠ k in atTop,
      surfaceRootedWPLaw B (g k) (n k) (hs k)
        {Gamma | area Gamma univ ≤ (M : ℝ≥0∞)} = 0 := by
  intro M
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / (2 * Real.pi) + 2)
  filter_upwards [tendsto_atTop.mp hg N] with k hk
  apply surfaceRootedWPLaw_low_area_zero
  have hD : (M : ℝ) / (2 * Real.pi) < (N : ℝ) - 2 := by linarith
  have hm := (div_lt_iff₀ hpi).mp hD
  have hNk : (N : ℝ) ≤ (g k : ℝ) := by exact_mod_cast hk
  have hstep : (N : ℝ) - 2 ≤ 2 * (g k : ℝ) - 2 + (n k : ℝ) := by
    linarith [(show (0 : ℝ) ≤ (g k : ℝ) from Nat.cast_nonneg _),
      (show (0 : ℝ) ≤ (n k : ℝ) from Nat.cast_nonneg _)]
  have hreal : (M : ℝ) < 2 * Real.pi * (2 * (g k : ℝ) - 2 + (n k : ℝ)) :=
    hm.trans_le (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hstep hpi.le)
  rw [← ENNReal.ofReal_natCast M]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hreal)).mpr hreal

/-- The normal original WP FULL-window limit has no finite-area FG group.
The actual source area-escape estimate is proved internally above. -/
theorem actual_source_limit_ae_fg_infinite_area (B : SourceBundle A hcomplete)
    (g n : ℕ → ℕ) (hs : ∀ k, WP.Stable (g k) (n k))
    (hpos : ∀ k, G.wpMeasure (g k) (n k) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto g atTop atTop) (mu : Measure SurfaceGroup) [IsFiniteMeasure mu]
    (hTV : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((surfaceRootedWPLaw B (g k) (n k) (hs k)).map (fun Gamma => actualFullWindow Gamma N))
      (mu.map (fun Gamma => actualFullWindow Gamma N))) atTop (𝓝 0)) :
    ∀ᵐ Gamma ∂mu, Gamma.val.group.FG → area Gamma univ = ⊤ := by
  let (k : ℕ) : IsProbabilityMeasure (surfaceRootedWPLaw B (g k) (n k) (hs k)) :=
    surfaceRootedWPLaw_isProbability B (g k) (n k) (hs k) (hpos k)
  exact ae_fg_implies_infinite_area_of_full_window_tv mu
    (fun k => surfaceRootedWPLaw B (g k) (n k) (hs k)) hTV (source_area_escape B g n hs hg)

/-- The ORIGINAL WP/area-rooted full-window limit has infinite ACTUAL area
almost surely. The finite-window argument uses the proved finite generation
of the same actual finite-area deck group. -/
theorem actual_source_limit_ae_infinite_area (B : SourceBundle A hcomplete)
    (g n : ℕ → ℕ) (hs : ∀ k, WP.Stable (g k) (n k))
    (hpos : ∀ k, G.wpMeasure (g k) (n k) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto g atTop atTop) (mu : Measure SurfaceGroup) [IsFiniteMeasure mu]
    (hTV : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((surfaceRootedWPLaw B (g k) (n k) (hs k)).map (fun Gamma => actualFullWindow Gamma N))
      (mu.map (fun Gamma => actualFullWindow Gamma N))) atTop (𝓝 0)) :
    ∀ᵐ Gamma ∂mu, area Gamma univ = ⊤ := by
  filter_upwards [actual_source_limit_ae_fg_infinite_area B g n hs hpos hg mu hTV]
    with Gamma hGamma
  by_contra hfinite
  exact hfinite (hGamma (OrdinaryFiniteAreaFG.finite_area_finitelyGenerated Gamma hfinite))

end WP.V5.Local.ConformalWitness.CovolumeWindows
