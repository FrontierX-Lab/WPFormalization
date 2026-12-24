import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairFibre
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairReadout

/-! Borel identification and WP integrability of the original (T.3)
overlap and coincidence term. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

universe u v w z

namespace WP.V5.NSSecond

open Set MeasureTheory
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open scoped ENNReal BigOperators

private def signedNativePairSum (f q : ℝ → ℝ) (T : ℝ) (Γ : SurfaceGroup) : ℝ :=
  (nativeIntersectingPairIntegral T
    (fun p => ENNReal.ofReal (weightAtLength f T (pslWaistLength p.1.2) *
      weightAtLength q T (pslWaistLength p.2))) Γ).toReal -
  (nativeIntersectingPairIntegral T
    (fun p => ENNReal.ofReal (-(weightAtLength f T (pslWaistLength p.1.2) *
      weightAtLength q T (pslWaistLength p.2)))) Γ).toReal

private theorem measurable_signedNativePairSum (f q : ℝ → ℝ)
    (hf : Measurable f) (hq : Measurable q) (T : ℝ) :
    Measurable (signedNativePairSum f q T) := by
  have hW : Measurable (fun p : (SurfaceGroup × PSL2) × PSL2 =>
      weightAtLength f T (pslWaistLength p.1.2) * weightAtLength q T (pslWaistLength p.2)) :=
    ((measurable_weightAtLength f hf T).comp
      (measurable_pslWaistLength.comp measurable_fst.snd)).mul
      ((measurable_weightAtLength q hq T).comp (measurable_pslWaistLength.comp measurable_snd))
  exact (measurable_nativeIntersectingPairIntegral T _ hW.ennreal_ofReal).ennreal_toReal.sub
    (measurable_nativeIntersectingPairIntegral T _ hW.neg.ennreal_ofReal).ennreal_toReal

set_option maxHeartbeats 1000000 in
-- The signed readout rewrites both native integrals to the same physical catalogue.
private theorem signedNativePairSum_eq_original (B : BorderedGeometry.{u, w})
    (h : DeckRegularity B.surface) (hc : B.surface.domain = univ) (f q : ℝ → ℝ)
    (hf : Measurable f) (hq : Measurable q) (T : ℝ) :
    signedNativePairSum f q T (sourceGroup B.surface h) = intersectingPairSum B f q T := by
  have hW : Measurable (fun p : ℝ × ℝ => weightAtLength f T p.1 * weightAtLength q T p.2) :=
    ((measurable_weightAtLength f hf T).comp measurable_fst).mul
      ((measurable_weightAtLength q hq T).comp measurable_snd)
  have hNeg : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (-(weightAtLength f T p.1 * weightAtLength q T p.2))) := hW.neg.ennreal_ofReal
  unfold signedNativePairSum
  rw [nativeIntersectingPairIntegral_eq_original B h hc T _ hW.ennreal_ofReal,
    nativeIntersectingPairIntegral_eq_original B h hc T _ hNeg,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),←Finset.sum_sub_distrib,
    intersectingPairSum_eq_pairCatalogue]
  apply Finset.sum_congr rfl
  intro p _hp
  let x := primitiveWeight B f T p.val.1.val * primitiveWeight B q T p.val.2.val
  change (ENNReal.ofReal x).toReal - (ENNReal.ofReal (-x)).toReal = x
  by_cases hx : 0 ≤ x
  · rw [ENNReal.toReal_ofReal hx, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx),
      ENNReal.toReal_zero, sub_zero]
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx),ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (neg_nonneg.mpr (le_of_not_ge hx)),zero_sub,neg_neg]

/-- The actual nonsimple overlap statistic is Borel on the original WP
moduli. The selected native representatives are counted through the
same source bundle, and coincidences retain their full weight. -/
theorem actual_intersectingPairSum_measurable
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    {A : AmbientRealization H} {hc : CompleteAmbient A} (SB : SourceBundle A hc)
    {g n : ℕ} (hs : WP.Stable g n) (f q : ℝ → ℝ) (hf : Measurable f) (hq : Measurable q)
    (T : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      intersectingPairSum (A.model g n X) f q T) := by
  have hMeas : Measurable (SB.group g n hs) := (SB.measurableGroup g n hs).subtype_mk
  have he : (fun X : G.Moduli g n (fun _ => 0) => intersectingPairSum (A.model g n X) f q T) =
      (signedNativePairSum f q T) ∘ (SB.group g n hs) := by
    funext X
    exact (signedNativePairSum_eq_original (A.model g n X) (SB.regularity g n hs X)
      (hc g n X) f q hf hq T).symm
  rw [he]
  exact (measurable_signedNativePairSum f q hf hq T).comp hMeas

set_option maxHeartbeats 1000000 in
-- Converting the positive bound to the Bochner integral unfolds the original source family.
/-- The original (T.3) O(g) estimate also holds for the Bochner integral
of the absolute value of the now Borel actual statistic. -/
theorem actual_intersectingPairSum_wp_integrable_and_bound
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (Top : MulticurveTopology.{u, v, w, z} G H) (hc : CompleteAmbient A)
    {SB : SourceBundle A hc} (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)
    (T ell U : ℝ) (hT : 0 ≤ T) (hell : 0 < ell) (hLU : ell ≤ U) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 3 ≤ N ∧ ∀ (g n : ℕ), WP.Stable g n → N ≤ g →
      (n:ℝ)/(g:ℝ) ∈ Icc ell U → ∀ (f q : ℝ → ℝ) (b₀ b₁ : ℝ),
      0 ≤ b₀ → 0 ≤ b₁ → Measurable f → Measurable q →
      (∀ x, |f x| ≤ b₀) → (∀ x, |q x| ≤ b₁) →
      Integrable (fun X => intersectingPairSum (A.model g n X) f q T) (wpProbability G g n) ∧
        (∫ X, |intersectingPairSum (A.model g n X) f q T| ∂wpProbability G g n) ≤
          C * b₀ * b₁ * (g : ℝ) := by
  obtain ⟨C, N, hC, hN, hB⟩ :=
    actual_intersecting_pair_wp_positive_compact A Top hc W Slices T ell U hT hell hLU
  refine ⟨C,N,hC,hN,?_⟩
  intro g n hs hg hd f q b₀ b₁ hb₀ hb₁ hf hq hfBd hqBd
  have hm := actual_intersectingPairSum_measurable SB hs f q hf hq T
  have hBound := hB g n hs hg hd f q b₀ b₁ hb₀ hb₁ hf hq hfBd hqBd
  constructor
  · refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simpa only [Real.norm_eq_abs, lt_top_iff_ne_top] using hBound.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
      hm.abs.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ C*b₀*b₁*(g:ℝ) by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound

end WP.V5.NSSecond
