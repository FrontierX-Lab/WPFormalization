import Papers.WP.Proof.Local.DenseNonsimpleL1.MixedDisjoint
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.MixedMoment

/-! The original signed disjoint nonsimple second moment at finite positive
cusp density. The coincident and intersecting pairs have the printed O(g)
absolute mean on the same WP samples. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped BigOperators ENNReal _root_.Topology

namespace WP.V5.AHPairWindows
open WP WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.NSSecond WP.V5.DenseNonsimpleL1 WP.V5.OrbitalPartition
open WP.V5.Stage1.NonsimpleFunctional

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hcA : CompleteAmbient A) {SB : SourceBundle A hcA}
  (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)
  (Top : MulticurveTopology.{u,v,w,z} G H)

include hcA W₀ Slices N Top in
/-- Both signed tests are on the original common WP surface. Removing the
overlap is justified by the actual order-g estimate, including the diagonal. -/
theorem original_positive_signed_disjoint_nonsimple_mixed
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C) :
    let μ := fun m => wpProbability G (gs m) (ns m)
    let D := fun m X => disjointTracePairSum (A.model (gs m) (ns m) X) f q T
    let E := fun m X => intersectingPairSum (A.model (gs m) (ns m) X) f q T
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ m in atTop, Integrable (E m) (μ m) ∧ Integrable (D m) (μ m) ∧
      (∫ X, |E m X| ∂μ m) ≤ K * B * C * (gs m : ℝ)) ∧
    Tendsto (fun m => (∫ X, D m X ∂μ m) / (gs m : ℝ) ^ 2) atTop
      (𝓝 (nonsimpleFunctional M lam f T * nonsimpleFunctional M lam q T)) := by
  intro μ D E
  let F m (X : G.Moduli (gs m) (ns m) (fun _ => 0)) :=
    nonsimpleOrbital (A.model (gs m) (ns m) X) f T * nonsimpleOrbital (A.model (gs m) (ns m) X) q T
  obtain ⟨hProduct, hLimit⟩ := WP.V5.NonsimpleL2.original_nonsimple_mixed_second_moment
    A hcA W₀ Slices M N Top gs ns hg lam hlam hd f q T T B C hf hq
  obtain ⟨K, G₀, hK, hG₀, hBound⟩ := actual_intersecting_pair_wp_positive_compact
    A Top hcA W₀ Slices T (lam / 2) (lam + 1) hf.1 (by linarith) (by linarith)
  have hCompact : ∀ᶠ m in atTop, (ns m : ℝ) / (gs m : ℝ) ∈ Icc (lam / 2) (lam + 1) :=
    hd.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hData : ∀ᶠ m in atTop, Integrable (E m) (μ m) ∧ Integrable (D m) (μ m) ∧
      (∫ X, |E m X| ∂μ m) ≤ K * B * C * (gs m : ℝ) := by
    filter_upwards [hProduct, hCompact, hg.eventually_ge_atTop G₀] with m hPm hRat hGenus
    have hs : Stable (gs m) (ns m) := by unfold Stable; omega
    have hAbs := hBound (gs m) (ns m) hs hGenus hRat f q B C
      hf.2.1 hq.2.1 hf.2.2.1 hq.2.2.1 hf.2.2.2.2.1 hq.2.2.2.2.1
    have hMeas := actual_intersectingPairSum_measurable SB hs f q hf.2.2.1 hq.2.2.1 T
    have hOverlap : Integrable (E m) (μ m) := ⟨hMeas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_norm _).mpr (by
        simpa only [Real.norm_eq_abs] using (hAbs.trans_lt ENNReal.ofReal_lt_top))⟩
    refine ⟨hOverlap, (hPm.sub hOverlap).congr (Eventually.of_forall (fun X =>
      (disjointTracePairSum_eq_product_sub_overlap (A.model (gs m) (ns m) X) f q T).symm)), ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => abs_nonneg _))
      hMeas.abs.aestronglyMeasurable]
    have hB := hf.2.1
    have hC := hq.2.1
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ K * B * C * (gs m : ℝ) by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hAbs
  refine ⟨⟨K, hK, hData⟩, ?_⟩
  have hScale := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hg
  have hError : Tendsto (fun m => (∫ X, E m X ∂μ m) / (gs m : ℝ) ^ 2) atTop (𝓝 0) := by
    have hSmall := hScale.const_div_atTop (K * B * C)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hData, hg.eventually_ge_atTop 1, hSmall.eventually_lt_const hε] with m hm hn hSm
    have hPos : 0 < (gs m : ℝ) := by exact_mod_cast (show 0 < gs m by omega)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (sq_nonneg (gs m : ℝ))]
    calc
      _ ≤ (K * B * C * (gs m : ℝ)) / (gs m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans hm.2.2) (sq_nonneg _)
      _ = (K * B * C) / (gs m : ℝ) := by
        rw [pow_two, div_mul_eq_div_div, mul_div_cancel_right₀ _ hPos.ne']
      _ < ε := hSm
  have h := hLimit.sub hError
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hData, hProduct] with m hm hPm
  change (∫ X, F m X ∂μ m) / (gs m : ℝ) ^ 2 - (∫ X, E m X ∂μ m) / (gs m : ℝ) ^ 2 = _
  rw [← sub_div, ← integral_sub (show Integrable (F m) (μ m) from hPm) hm.1]
  apply congrArg (fun y : ℝ => y / (gs m : ℝ) ^ 2)
  exact integral_congr_ae (Eventually.of_forall (fun X =>
    (disjointTracePairSum_eq_product_sub_overlap (A.model (gs m) (ns m) X) f q T).symm))

end WP.V5.AHPairWindows
