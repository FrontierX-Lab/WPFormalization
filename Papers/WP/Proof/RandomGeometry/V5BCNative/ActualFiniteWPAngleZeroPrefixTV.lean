import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPDictionary
import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixTV.SourceTarget
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.WPMarkedPrefix
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.CutPair

/-! The uniformly marked original WP code has the angle-zero finite full
prefix law. Its total variation comparison uses the genuine angle-zero
spine and the same early-tip cemetery as the original prefix code. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External WP.External.HyperbolicPacking

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common Common.Followup WP.V5.Brownian.BC.Geometry GrowingPrefixTV
open WP.V5.Brownian.Classical
open WP.V5.Brownian.BC.FirstCut

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N + 2)}

/-- The actual original WP full prefix pushforward, including stopped prefixes. -/
def actualFiniteWPPrefixProbability (W : ClassicalWPTypeSource B 0 (N + 2) hs) (h : ℕ) :
    ProbabilityMeasure (FullPrefixCarrier h) := by
  have hStable := hs
  unfold WP.Stable at hStable
  refine ⟨(sourceMarkedTreeLaw (actualFiniteWPDictionary W)).map (actualPrefixCode h),?_⟩
  rw [sourceMarkedTreeLaw_eq (actualFiniteWPDictionary W),
    ←finitePrefixProbability_original_pushforward zeroSpineType N h (by omega)]
  infer_instance

/-- The original WP full prefix and genuine strict angle-zero spine have
exactly the original sup-events total variation distance. -/
theorem actual_finite_wp_angle_zero_prefix_tv (W : ClassicalWPTypeSource B 0 (N + 2) hs)
    (S : ClassicalSpineSource zeroSpineType) (h : ℕ) :
    totalVariationDistance (actualFiniteWPPrefixProbability W h)
      (infinitePrefixProbability zeroSpineType h) = nativePrefixTV zeroSpineType N h ∧
    (infinitePrefixProbability zeroSpineType h).toMeasure =
      S.probability.map (fun z => (Sum.inr (takePrefix h z.val) : FullPrefixCarrier h)) := by
  have hStable := hs
  unfold WP.Stable at hStable
  have hN : 0 < N := by omega
  have hWP : actualFiniteWPPrefixProbability W h =
      finitePrefixProbability zeroSpineType N hN h := by
    apply Subtype.ext
    change (sourceMarkedTreeLaw (actualFiniteWPDictionary W)).map (actualPrefixCode h) =
      (finitePrefixProbability zeroSpineType N hN h).toMeasure
    rw [sourceMarkedTreeLaw_eq (actualFiniteWPDictionary W)]
    exact (finitePrefixProbability_original_pushforward zeroSpineType N h hN).symm
  refine ⟨?_,infinitePrefixProbability_original_source zeroSpineType S h⟩
  rw [hWP,nativePrefixTV_positive zeroSpineType N h hN]
  rfl

/-- Growing prefixes on the original WP source satisfy the angle-zero TV limit. -/
theorem actual_finite_wp_angle_zero_growing_prefix_tv
    (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k + 1) + 2) (by unfold WP.Stable; omega))
    (S : ClassicalSpineSource zeroSpineType) (d : ℕ → ℕ)
    (hd : Tendsto (fun N => (d N : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k => totalVariationDistance (actualFiniteWPPrefixProbability (W k) (d (k + 1)))
      (infinitePrefixProbability zeroSpineType (d (k + 1)))) atTop (𝓝 0) := by
  obtain ⟨_,_,_,hGrow⟩ := actual_native_growing_prefix_comparison
  have hTV : (fun k => totalVariationDistance (actualFiniteWPPrefixProbability (W k) (d (k + 1)))
      (infinitePrefixProbability zeroSpineType (d (k + 1)))) =
      fun k => nativePrefixTV zeroSpineType (k + 1) (d (k + 1)) :=
    funext fun k => (actual_finite_wp_angle_zero_prefix_tv (W k) S (d (k + 1))).1
  rw [hTV]
  exact (hGrow zeroSpineType d hd).comp (tendsto_add_atTop_nat 1)

/-- The original WP prefix TV at square-root depth satisfies the same uniform bound. -/
theorem actual_finite_wp_angle_zero_prefix_tv_sqrt_bound
    (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k + 1) + 2) (by unfold WP.Stable; omega))
    (S : ClassicalSpineSource zeroSpineType) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Filter.limsup (fun k => totalVariationDistance
        (actualFiniteWPPrefixProbability (W k) (floorSqrtDepth δ (k + 1)))
        (infinitePrefixProbability zeroSpineType (floorSqrtDepth δ (k + 1)))) atTop ≤ C * δ := by
  obtain ⟨C,hC,hδ,_⟩ := actual_native_growing_prefix_comparison
  refine ⟨C,hC,fun δ hδ₀ hδ₁ => ?_⟩
  have hTV (k : ℕ) := (actual_finite_wp_angle_zero_prefix_tv (W k) S
    (floorSqrtDepth δ (k + 1))).1
  simp_rw [hTV, limsup_successor (fun N => nativePrefixTV zeroSpineType N (floorSqrtDepth δ N))]
  exact hδ zeroSpineType δ hδ₀ hδ₁

end WP.V5.Brownian.BC.FiniteForestGeometry
