import Papers.WP.Proof.Spectral.Huang.InverseShortCurveMean.Kernel
import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.SimpleInverseExpectation

/-! Actual original one-curve inverse-length expectation, with fixed physical normalization. -/

noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace WP.V5.Spectral.InverseShort
open WP WP.External WP.V5.Stage1.RegularizedHeat.HeatExpectation

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top)

/-- The full original SIMPLE catalogue, once per unoriented primitive. -/
def simpleCountWeight {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ _gamma ∈ simpleLengthFamily (H := H) X 1, (1 : ℝ≥0∞)

theorem simpleCountWeight_eq_orbits {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :
    simpleCountWeight (H := H) X = ∑ o : Top.Orbit g n 1,
      Top.orbitSum o (WP.Critical.cutLengthTest 1 1) X := by
  classical
  let A := {gamma : H.Primitive g n X // H.simple gamma}
  let S : Set A := {gamma | H.length gamma.val ≤ 1}
  let e : S ≃ {gamma : H.Primitive g n X // gamma ∈ simpleLengthFamily (H := H) X 1} :=
    { toFun := fun gamma => ⟨gamma.val.val,
        (mem_simpleLengthFamily (H := H) X 1 _).mpr ⟨gamma.property, gamma.val.property⟩⟩
      invFun := fun gamma => ⟨⟨gamma.val,
        ((mem_simpleLengthFamily (H := H) X 1 _).mp gamma.property).2⟩,
        ((mem_simpleLengthFamily (H := H) X 1 _).mp gamma.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  symm
  calc
    _ = ∑' j : allSimpleIndex Top X,
        WP.Critical.cutLengthTest 1 1 (fun _ => H.length (j.2.val 0)) := by
      symm
      rw [ENNReal.tsum_sigma', tsum_fintype]
      apply Finset.sum_congr rfl
      intro o _
      apply tsum_congr
      intro gamma
      congr 1
      funext i
      rw [Fin.eq_zero i]
    _ = ∑' gamma : A, WP.Critical.cutLengthTest 1 1 (fun _ => H.length gamma.val) :=
      (allSimpleIndexEquiv Top X).tsum_eq (fun gamma =>
        WP.Critical.cutLengthTest 1 1 (fun _ => H.length gamma.val))
    _ = ∑' gamma : A, S.indicator (fun _ => (1 : ℝ≥0∞)) gamma := by
      apply tsum_congr
      intro gamma
      have hmem : (fun _ : Fin 1 => H.length gamma.val) ∈ WP.Critical.cutLengthBox 1 1 ↔
          gamma ∈ S := by
        change ((∀ i : Fin 1, 0 ≤ H.length gamma.val) ∧
          (∀ i : Fin 1, H.length gamma.val ≤ 1)) ↔ H.length gamma.val ≤ 1
        simp only [forall_const, (H.length_pos gamma.val).le, true_and]
      by_cases hg : gamma ∈ S
      · simp only [WP.Critical.cutLengthTest, indicator_of_mem (hmem.mpr hg), indicator_of_mem hg]
      · simp only [WP.Critical.cutLengthTest, indicator_of_notMem (fun h => hg (hmem.mp h)),
          indicator_of_notMem hg]
    _ = ∑' gamma : S, (1 : ℝ≥0∞) := (tsum_subtype S (fun _ => (1 : ℝ≥0∞))).symm
    _ = ∑' gamma : {gamma : H.Primitive g n X //
        gamma ∈ simpleLengthFamily (H := H) X 1}, (1 : ℝ≥0∞) := e.tsum_eq (fun _ => (1 : ℝ≥0∞))
    _ = _ := by
      rw [tsum_fintype]
      exact (Finset.sum_subtype (simpleLengthFamily (H := H) X 1) (fun _ => Iff.rfl)
        (fun _ => (1 : ℝ≥0∞))).symm

include MI in
theorem simpleCountWeight_measurable {g n : ℕ} :
    Measurable (simpleCountWeight (H := H) (g := g) (n := n)) := by
  have he : simpleCountWeight (H := H) (g := g) (n := n) =
      fun X => ∑ o : Top.Orbit g n 1, Top.orbitSum o (WP.Critical.cutLengthTest 1 1) X :=
    funext (simpleCountWeight_eq_orbits Top)
  rw [he]
  exact Finset.measurable_sum _ (fun o _ => MI.orbitSum_measurable o _
    (WP.Critical.cutLengthTest_measurable 1 1))

include MI in
/-- ALL stable ambient types allowed by the original MI law. No density bound. -/
theorem one_curve_inverse_mean_le_count {g n : ℕ} (hs : Stable g n)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0)) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    (∫⁻ X, simpleInverseWeight (H := H) X d ∂G.wpMeasure g n (fun _ => 0)) ≤
      ENNReal.ofReal (4 * Real.exp 1 * d) *
        ∫⁻ X, simpleCountWeight (H := H) X ∂G.wpMeasure g n (fun _ => 0) := by
  classical
  simp_rw [simpleInverseWeight_eq_orbitSum Top, simpleCountWeight_eq_orbits Top]
  rw [lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o _
      (inverseOneCurveTest_measurable d)),
    lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o _
      (WP.Critical.cutLengthTest_measurable 1 1)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o _
  rw [MI.orbit_integral o hs h11 h20 _ (inverseOneCurveTest_measurable d),
    MI.orbit_integral o hs h11 h20 _ (WP.Critical.cutLengthTest_measurable 1 1)]
  have hb := WP.Critical.CutGraphData.boundaryCount_pos (Top.cut o) (by norm_num : 1 ≤ 1)
    (Top.cut_connected o)
  let V0 := ∏ c, cuspVolume G ((Top.cut o).genus c) ((Top.cut o).boundaryCount c)
  have h0 : 0 ≤ V0 := Finset.prod_nonneg (fun c _ =>
    (WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G _ _ (Top.cut_stable o c) (hb c)).le)
  have hker := one_edge_inverse_kernel_comparison ((Top.cut o).volumeProduct G) V0 h0
    (fun x hx => (actual_cut_volume_interval G (Top.cut o) (Top.cut_stable o) hb x hx).1)
    (fun x hx => by
      have he := (actual_cut_volume_interval G (Top.cut o) (Top.cut_stable o) hb x
        (fun i => (hx i).1)).2
      simp only [Fin.sum_univ_one] at he
      exact he.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hx 0).2) h0)) d hd hd1
  simpa only [mul_assoc, mul_left_comm] using mul_le_mul_right hker (Top.coefficient o)

include MI in
theorem inverse_probability_mean_le_count {g n : ℕ} (hs : Stable g n)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0)) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    (∫⁻ X, simpleInverseWeight (H := H) X d ∂wpProbability G g n) ≤
      ENNReal.ofReal (4 * Real.exp 1 * d) *
        ∫⁻ X, simpleCountWeight (H := H) X ∂wpProbability G g n := by
  simp only [wpProbability, lintegral_smul_measure]
  simpa only [smul_eq_mul, mul_left_comm] using mul_le_mul_right
    (one_curve_inverse_mean_le_count Top MI hs h11 h20 d hd hd1)
    ((G.wpMeasure g n (fun _ => 0) Set.univ)⁻¹)

end WP.V5.Spectral.InverseShort
