import Papers.WP.Proof.Spectral.ActualCuspDenseTorusSimple.TorusNonseparatingVolume
import Papers.WP.Proof.External.BoundaryVolumeComparison
import Papers.WP.Proof.Spectral.ActualCuspDenseNonplanar.NonseparatingWeightedExpectation

/-! The actual torus nonseparating curve catalogue has bounded fixed-box
WP mean for every NN Borel Jacobian test. No moment field is assumed. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseTorusSimple
open WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.PositivePlanar.Weighted WP.V5.Stage1.SmallWaist

lemma torus_nonseparating_cut_volume_upper {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) {n : ℕ} (D : MulticurveCutData n 1)
    (hn : 1 ≤ n) (hQ : D.components = 1)
    (he : (∑ c, D.genus c) + 1 + 1 = 1 + D.components)
    (x : Fin 1 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    D.volumeProduct G x ≤ Real.exp (x 0) * volumeModel P 0 (n + 2) := by
  let c : Fin D.components := ⟨0, by omega⟩
  have hgc : D.genus c = 0 := by
    simpa only [Nat.sub_self] using OneEdgeCut.one_component_genus D hQ he c
  have hbc := OneEdgeCut.one_component_boundaryCount D hQ c
  have hV := wpVolume_genus_zero_boundary_upper P G (D.boundaryCount c)
    (by rw [hbc]; omega) (D.boundaryLengths x c)
    (multicurve_boundaryLengths_nonneg D x hx c)
  have hs : Real.exp ((∑ i, D.boundaryLengths x c i) / 2) = Real.exp (x 0) := by
    have hh := multicurve_boundary_exp_product D x
    rw [OneEdgeCut.prod_one_component D hQ c] at hh
    simpa only [Fin.sum_univ_one] using hh
  have hvC : cuspVolume G 0 (D.boundaryCount c) = volumeModel P 0 (n + 2) := by
    rw [hbc, Geometry.cuspVolume_eq_volumeModel P G 0 (n + 2) (by unfold Stable; omega)]
  rw [hs, hvC] at hV
  unfold MulticurveCutData.volumeProduct
  rw [OneEdgeCut.prod_one_component D hQ c, hgc]
  exact hV

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include MI

lemma positive_genus_one_edge_mean_upper_two_cusps {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hvol : 0 < volumeModel P g n) (o : T.Orbit g n 1)
    (L B : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hV : ∀ t ∈ Icc (0 : ℝ) L, (T.cut o).volumeProduct G (fun _ => t) ≤ B) :
    (∫⁻ X : G.Moduli g n (fun _ => 0), T.orbitSum o (lengthTest L f) X
      ∂wpProbability G g n) ≤
      ENNReal.ofReal (B / volumeModel P g n) * (∫⁻ t in Icc 0 L, f t * ENNReal.ofReal t) := by
  have hs : Stable g n := by unfold Stable; omega
  have hmass : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (volumeModel P g n) := by
    rw [← WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ hs (fun _ => le_rfl))).symm
  rw [wpProbability, lintegral_smul_measure, smul_eq_mul,
    MI.orbit_integral o hs (by intro he; cases Prod.mk.inj he; omega)
      (by intro he; cases Prod.mk.inj he; omega) _ (lengthTest_measurable L f hf)]
  have hi := one_edge_scalar_integral_upper ((T.cut o).volumeProduct G) L B f hV
  have hc := mul_le_mul' (multicurve_coefficient_le_one T o) hi
  rw [one_mul] at hc
  apply (mul_le_mul' le_rfl hc).trans_eq
  rw [hmass, ← ENNReal.ofReal_inv_of_pos hvol, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hvol.le)]
  congr 1
  congr 1
  ring

theorem torus_nonseparating_weighted_nn_upper (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ L : ℝ, L ≤ R → ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ X : G.Moduli 1 n (fun _ => 0),
        WP.V5.Stage1.NonseparatingMean.curveSum T X L f ∂wpProbability G 1 n) ≤
        ENNReal.ofReal C * (∫⁻ t in Icc 0 L, f t * ENNReal.ofReal t) := by
  obtain ⟨C, hC, N, hN, hb⟩ := torus_nonseparating_volume_bound P G
  refine ⟨Real.exp R * C, mul_pos (Real.exp_pos _) hC, N + 2, by omega, ?_⟩
  intro n hn L hL f hf
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hV := diagonal_volume_pos_nonempty P 1 n hn1 (by unfold Stable; omega)
  have hchild := diagonal_volume_pos_nonempty P 0 (n + 2) (by omega)
    (by unfold Stable; omega)
  have horbit (o : NonseparatingOrbit T 1 n) :
      (∫⁻ X : G.Moduli 1 n (fun _ => 0), T.orbitSum o.val (lengthTest L f) X
        ∂wpProbability G 1 n) ≤
        ENNReal.ofReal (Real.exp R * C) * (∫⁻ t in Icc 0 L, f t * ENNReal.ofReal t) := by
    have hi := positive_genus_one_edge_mean_upper_two_cusps T MI (by norm_num) hn2 hV o.val L
      (Real.exp R * volumeModel P 0 (n + 2)) f hf (by
        intro t ht
        apply (torus_nonseparating_cut_volume_upper G (T.cut o.val) hn1 o.property
          (T.cut_euler o.val) (fun _ => t) (fun _ => ht.1)).trans
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (ht.2.trans hL)) hchild.le)
    apply hi.trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = Real.exp R * (volumeModel P 0 (n + 2) / volumeModel P 1 n) := by ring
      _ ≤ Real.exp R * C := mul_le_mul_of_nonneg_left (hb n (by omega)) (Real.exp_pos _).le
  simp_rw [WP.V5.Stage1.NonseparatingMean.curveSum_eq_orbitSum T]
  rw [lintegral_finsetSum _ (fun o _ =>
    MI.orbitSum_measurable o.val _ (lengthTest_measurable L f hf))]
  calc
    _ ≤ ∑ _o : NonseparatingOrbit T 1 n,
        ENNReal.ofReal (Real.exp R * C) * (∫⁻ t in Icc 0 L, f t * ENNReal.ofReal t) :=
      Finset.sum_le_sum (fun o _ => horbit o)
    _ = (Fintype.card (NonseparatingOrbit T 1 n) : ℝ≥0∞) *
        (ENNReal.ofReal (Real.exp R * C) * (∫⁻ t in Icc 0 L, f t * ENNReal.ofReal t)) := by simp
    _ ≤ 1 * (ENNReal.ofReal (Real.exp R * C) * (∫⁻ t in Icc 0 L, f t * ENNReal.ofReal t)) := by
      apply mul_le_mul' _ le_rfl
      exact_mod_cast primitiveNonseparatingOrbit_card_le_one T 1 n
    _ = _ := one_mul _

end WP.V5.Stage1.RegularizedHeat.CuspDenseTorusSimple
