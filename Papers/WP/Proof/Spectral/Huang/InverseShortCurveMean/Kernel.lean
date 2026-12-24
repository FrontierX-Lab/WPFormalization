import Papers.WP.Proof.Spectral.Huang.InverseShortCurveMean.Volume
import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.OneCurveInverseIntegral
import Papers.WP.Proof.Critical.CutBoxIntegral

/-! Actual original one-curve inverse-length expectation, with fixed physical normalization. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace WP.V5.Spectral.InverseShort
open WP WP.External WP.V5.Stage1.RegularizedHeat.HeatExpectation

/-- The inverse factor cancels the ORIGINAL one-edge Jacobian. -/
theorem one_edge_inverse_kernel_comparison (V : (Fin 1 → ℝ) → ℝ) (V0 : ℝ)
    (h0 : 0 ≤ V0) (hlo : ∀ x, (∀ i, 0 ≤ x i) → V0 ≤ V x)
    (hup : ∀ x, (∀ i, x i ∈ Icc (0 : ℝ) 1) → V x ≤ Real.exp 1 * V0)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    (∫⁻ x : Fin 1 → ℝ in {x | ∀ i, 0 ≤ x i},
      inverseOneCurveTest d x * ENNReal.ofReal (V x) * ∏ i, ENNReal.ofReal (x i)) ≤
    ENNReal.ofReal (4 * Real.exp 1 * d) *
      ∫⁻ x : Fin 1 → ℝ in {x | ∀ i, 0 ≤ x i},
        WP.Critical.cutLengthTest 1 1 x * ENNReal.ofReal (V x) *
          ∏ i, ENNReal.ofReal (x i) := by
  classical
  let S : Set (Fin 1 → ℝ) := {x | ∀ i, 0 ≤ x i}
  let box : Set (Fin 1 → ℝ) := Icc (fun _ => (0 : ℝ)) (fun _ => d)
  let shell : Set (Fin 1 → ℝ) := Icc (fun _ => (1/2 : ℝ)) (fun _ => 1)
  have hbox : MeasurableSet box := measurableSet_Icc
  have hsh : MeasurableSet shell := measurableSet_Icc
  have bsub : box ⊆ S := fun _ hx => hx.1
  have ssub : shell ⊆ S := fun x hx i => (by norm_num : (0:ℝ) ≤ 1/2).trans (hx.1 i)
  have bvol : volume box = ENNReal.ofReal d := by
    simp [box, Real.volume_Icc_pi]
  have svol : volume shell = ENNReal.ofReal (1/2 : ℝ) := by
    rw [Real.volume_Icc_pi]
    simp only [Fin.prod_univ_one]
    congr 1
    norm_num
  have hupper : (∫⁻ x in S, inverseOneCurveTest d x * ENNReal.ofReal (V x) *
      ∏ i, ENNReal.ofReal (x i)) ≤ ENNReal.ofReal (Real.exp 1 * V0 * d) := by
    calc
      _ ≤ ∫⁻ x in S, box.indicator (fun _ => ENNReal.ofReal (Real.exp 1 * V0)) x := by
        apply lintegral_mono
        intro x
        by_cases hx : 0 < x 0 ∧ x 0 ≤ d
        · have hm : x ∈ box := by
            constructor <;> intro i <;> rw [Fin.eq_zero i]
            · exact hx.1.le
            · exact hx.2
          have he : ENNReal.ofReal (1 / x 0) * ENNReal.ofReal (x 0) = 1 := by
            rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num) hx.1.le),
              one_div_mul_cancel hx.1.ne', ENNReal.ofReal_one]
          simp only [inverseOneCurveTest, ite_eq_left hx, Fin.prod_univ_one, indicator_of_mem hm]
          calc
            _ = ENNReal.ofReal (V x) * (ENNReal.ofReal (1 / x 0) * ENNReal.ofReal (x 0)) := by
              ac_rfl
            _ = ENNReal.ofReal (V x) := by rw [he, mul_one]
            _ ≤ _ := ENNReal.ofReal_le_ofReal (hup x (fun i =>
              ⟨hm.1 i, (hm.2 i).trans hd1⟩))
        · simp only [inverseOneCurveTest, ite_eq_right hx, zero_mul]
          exact zero_le
      _ = _ := by
        rw [lintegral_indicator_const hbox, Measure.restrict_apply hbox,
          inter_eq_left.mpr bsub, bvol, ← ENNReal.ofReal_mul (by positivity)]
  have hlower : ENNReal.ofReal (V0 / 4) ≤
      ∫⁻ x in S, WP.Critical.cutLengthTest 1 1 x * ENNReal.ofReal (V x) *
        ∏ i, ENNReal.ofReal (x i) := by
    calc
      _ = ∫⁻ x in S, shell.indicator (fun _ => ENNReal.ofReal (V0 / 2)) x := by
        rw [lintegral_indicator_const hsh, Measure.restrict_apply hsh,
          inter_eq_left.mpr ssub, svol, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ shell
        · rw [indicator_of_mem hx]
          have hx0 : ∀ i, 0 ≤ x i := ssub hx
          have hcb : x ∈ WP.Critical.cutLengthBox 1 1 :=
            ⟨hx0, hx.2⟩
          simp only [WP.Critical.cutLengthTest, indicator_of_mem hcb, one_mul,
            Fin.prod_univ_one]
          rw [← ENNReal.ofReal_mul (h0.trans (hlo x hx0))]
          apply ENNReal.ofReal_le_ofReal
          have hb : (1/2 : ℝ) ≤ x 0 := hx.1 0
          nlinarith [hlo x hx0]
        · rw [indicator_of_notMem hx]
          exact zero_le
  calc
    _ ≤ ENNReal.ofReal (Real.exp 1 * V0 * d) := hupper
    _ = ENNReal.ofReal (4 * Real.exp 1 * d) * ENNReal.ofReal (V0 / 4) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ _ := by gcongr

end WP.V5.Spectral.InverseShort
