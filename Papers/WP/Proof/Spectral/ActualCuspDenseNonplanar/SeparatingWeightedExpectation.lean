import Papers.WP.Proof.Spectral.ActualCuspDenseNonplanar.UniformSeparatingVolume
import Papers.WP.Proof.Spectral.ActualCuspDenseNonplanar.NonseparatingWeightedExpectation

/-! The fixed-small-genus convolution patch and existing large-genus law
are consumed by the actual complete two-positive-genus separating catalog. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
open WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.PositivePlanar.Weighted WP.V5.Stage1.SmallWaist

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include MI

theorem all_genus_separating_weighted_nn_upper (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, N ≤ n →
      ∀ L : ℝ, L ≤ R → ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ X : G.Moduli g n (fun _ => 0),
        WP.V5.Stage1.PositiveSeparatingMean.curveSum T X L f ∂wpProbability G g n) ≤
        ENNReal.ofReal C * (∫⁻ t in Icc 0 L, f t * ENNReal.ofReal t) := by
  obtain ⟨C, hC, N, hN, hb⟩ := all_positive_genus_separating_volume_bound P G
  refine ⟨Real.exp R * C, mul_pos (Real.exp_pos _) hC, N, hN, ?_⟩
  intro g hg n hn L hL f hf
  have hn1 : 1 ≤ n := hN.trans hn
  have hV := diagonal_volume_pos_nonempty P g n hn1 (by unfold Stable; omega)
  have horbit (o : PrimitiveSeparatingOrbit T g n) :
      (∫⁻ X : G.Moduli g n (fun _ => 0), T.orbitSum o.val (lengthTest L f) X
        ∂wpProbability G g n) ≤
        ENNReal.ofReal (Real.exp R * primitiveSeparatingOrbitWeight T o / volumeModel P g n) *
          (∫⁻ t in Icc 0 L, f t * ENNReal.ofReal t) := by
    apply positive_genus_one_edge_mean_upper T MI hg hn1 hV o.val L
      (Real.exp R * primitiveSeparatingOrbitWeight T o) f hf
    intro t ht
    apply (primitiveSeparatingOrbit_volume_upper T o (fun _ => t) (fun _ => ht.1)).trans
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (ht.2.trans hL))
      (primitiveSeparatingOrbitWeight_nonneg T o)
  simp_rw [WP.V5.Stage1.PositiveSeparatingMean.curveSum_eq_orbitSum T]
  rw [lintegral_finsetSum _ (fun o _ =>
    MI.orbitSum_measurable o.val _ (lengthTest_measurable L f hf))]
  calc
    _ ≤ ∑ o : PrimitiveSeparatingOrbit T g n,
        ENNReal.ofReal (Real.exp R * primitiveSeparatingOrbitWeight T o / volumeModel P g n) *
          (∫⁻ t in Icc 0 L, f t * ENNReal.ofReal t) := Finset.sum_le_sum (fun o _ => horbit o)
    _ = ENNReal.ofReal (Real.exp R * (∑ o : PrimitiveSeparatingOrbit T g n,
        primitiveSeparatingOrbitWeight T o) / volumeModel P g n) *
          (∫⁻ t in Icc 0 L, f t * ENNReal.ofReal t) := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg]
      · congr 2
        rw [Finset.mul_sum, Finset.sum_div]
      · intro o _
        exact div_nonneg (mul_nonneg (Real.exp_pos _).le
          (primitiveSeparatingOrbitWeight_nonneg T o)) hV.le
    _ ≤ ENNReal.ofReal (Real.exp R * C) * (∫⁻ t in Icc 0 L, f t * ENNReal.ofReal t) := by
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      have hs := primitiveSeparatingOrbit_weight_ratio_sum_le T (g := g) (n := n) hV
      change (∑ o : PrimitiveSeparatingOrbit T g n, primitiveSeparatingOrbitWeight T o) /
        volumeModel P g n ≤ _ at hs
      calc
        _ = Real.exp R * ((∑ o : PrimitiveSeparatingOrbit T g n,
            primitiveSeparatingOrbitWeight T o) / volumeModel P g n) := by ring
        _ ≤ Real.exp R * C :=
          mul_le_mul_of_nonneg_left (hs.trans (hb g hg n hn)) (Real.exp_pos _).le

end WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
