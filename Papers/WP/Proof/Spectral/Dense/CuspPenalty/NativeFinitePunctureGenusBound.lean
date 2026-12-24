import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SupercubicCollapse
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.NativeSpectrumPoint

/-! The actual P.2 upper rank estimate on the unsplit original spectrum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace WP.V5.DenseGeometry

open Set Filter MeasureTheory WP WP.External WP.Probability WP.V5.AmbientSpectral
open WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.DenseShifts WP.V5.DenseCapCount WP.V5.Stage1.SupercriticalActualRates
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Wrappers
open scoped ENNReal NNReal _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
  (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)

/-- P.2 at the original fourth-root rate, uniformly on every same-sample
surface, using the full finite native spectral catalogue. -/
theorem source_native_finite_puncture_microscopic_fourth_root_count
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      ∀ X : G.Moduli g (n g) (fun _ => 0), j ≤
        (nativeSourceSpectrumPointAg W hG S R g (n g) X).count ℝ≥0
          (nnrealPrefixWindow (Real.toNNReal (C * Real.sqrt (Real.sqrt ((g : ℝ)^3 / (n g : ℝ)))))) :=
  source_finite_puncture_microscopic_fourth_root_count_of_readout W hG
    (nativeSourceSpectrumPointAg W hG S R) (native_source_spectrum_point_Ag_toMeasure W hG S R)
    hClassical n hn j

/-- Every fixed positive scaled threshold contains arbitrarily many original
positive ranks in the deterministic supercubic branch. -/
theorem source_native_supercubic_scaled_levels_collapse
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hSuper : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop atTop)
    (j : ℕ) (M : ℝ≥0) (hM : 0 < M) :
    ∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _ => 0), j ≤
      (nativeSourceSpectrumPointAg W hG S R g (n g) X).count ℝ≥0 (nnrealPrefixWindow M) := by
  obtain ⟨C,_hC,hRate⟩ :=
    source_native_finite_puncture_microscopic_fourth_root_count W hG S R hClassical n hn j
  let q := fun g : ℕ => (g : ℝ)^3/(n g : ℝ)
  have hq : Tendsto q atTop (𝓝 0) :=
    hSuper.inv_tendsto_atTop.congr' (Eventually.of_forall fun g => inv_div _ _)
  have hroot := (Real.continuous_sqrt.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp hq)).const_mul C
  simp only [Real.sqrt_zero,mul_zero] at hroot
  have hMr : 0 < (M : ℝ) := NNReal.coe_pos.mpr hM
  filter_upwards [hRate,hroot.eventually_lt_const hMr] with g h hSmall
  intro X
  let ξ := nativeSourceSpectrumPointAg W hG S R g (n g) X
  let t := Real.toNNReal (C * Real.sqrt (Real.sqrt (q g)))
  have hle : t ≤ M := by
    change C * Real.sqrt (Real.sqrt (q g)) < (M : ℝ) at hSmall
    simpa only [t,Real.toNNReal_coe] using Real.toNNReal_mono hSmall.le
  have hCountSmall := ξ.count_spec ℝ≥0 (nnrealPrefixWindow t)
  have hCountLarge := ξ.count_spec ℝ≥0 (nnrealPrefixWindow M)
  change ξ.toMeasure (Iic _) = _ at hCountSmall hCountLarge
  have hCounts : (ξ.count ℝ≥0 (nnrealPrefixWindow t) : ℝ≥0∞) ≤
      ξ.count ℝ≥0 (nnrealPrefixWindow M) := by
    rw [←hCountSmall,←hCountLarge]
    exact measure_mono (Iic_subset_Iic.mpr hle)
  have hsmallRank : j ≤ ξ.count ℝ≥0 (nnrealPrefixWindow t) := h X
  have hlargeRank : ξ.count ℝ≥0 (nnrealPrefixWindow t) ≤ ξ.count ℝ≥0 (nnrealPrefixWindow M) := by
    exact_mod_cast hCounts
  exact hsmallRank.trans hlargeRank

/-- The original native point-process laws in the supercubic branch
escape every compact subset in the vague topology. -/
theorem source_native_supercubic_no_compact_spectral_mass
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hSuper : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop atTop)
    (K : Set (PointMeasure ℝ≥0)) (hK : IsCompact K) :
    ∀ᶠ g in atTop, wpProbability G g (n g)
      {X | nativeSourceSpectrumPointAg W hG S R g (n g) X ∈ K} = 0 := by
  obtain ⟨j,hj⟩ := exists_unit_prefix_count_bound_on_compact K hK
  filter_upwards [source_native_supercubic_scaled_levels_collapse W hG S R hClassical
    n hn hSuper j 1 zero_lt_one] with g hg
  have he : {X | nativeSourceSpectrumPointAg W hG S R g (n g) X ∈ K} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun X hX => (hj _ hX).not_ge (hg X)
  rw [he,measure_empty]

end WP.V5.DenseGeometry
