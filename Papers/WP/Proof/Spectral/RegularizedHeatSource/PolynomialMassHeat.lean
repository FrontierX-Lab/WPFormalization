import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic

/-! Positive-time heat convergence from a polynomial measure growth bound. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Stage1.RegularizedHeat

set_option maxHeartbeats 1500000 in
/-- A measure on nonnegative energies with polynomial counting growth has an
absolutely convergent transform at every time with positive real part. -/
theorem heat_integrable_of_polynomial_mass (μ : Measure ℝ) (hNeg : μ (Iio 0) = 0)
    (C : ℝ) (d : ℕ)
    (hMass : ∀ n : ℕ, μ (Icc 0 ((n : ℝ) + 1)) ≤ ENNReal.ofReal (C * ((n : ℝ) + 1)^d))
    (z : ℂ) (hz : 0 < z.re) : Integrable (fun x : ℝ => Complex.exp (-z * (x : ℂ))) μ := by
  let J (n : ℕ) : Set ℝ := Ico (n : ℝ) ((n : ℝ) + 1)
  have hJ : (⋃ n, J n) = Ici 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact (Nat.cast_nonneg n).trans hn.1
    · intro hx
      exact mem_iUnion.mpr ⟨⌊x⌋₊, Nat.floor_le hx, Nat.lt_floor_add_one x⟩
  have hDisj : Pairwise fun i j => Disjoint (J i) (J j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    have hNext {m n : ℕ} (h : m < n) : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    rcases lt_or_gt_of_ne hij with h | h
    · exact (not_lt_of_ge ((hNext h).trans hj.1)) hi.2
    · exact (not_lt_of_ge ((hNext h).trans hi.1)) hj.2
  let f (x : ℝ) := ENNReal.ofReal (Real.exp (-z.re * x))
  have hENorm (x : ℝ) : ‖Complex.exp (-z * (x : ℂ))‖ₑ = f x := by
    rw [← ofReal_norm, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  constructor
  · have h : Continuous (fun x : ℝ => Complex.exp (-z * (x : ℂ))) := by fun_prop
    exact h.aestronglyMeasurable
  change ∫⁻ x, ‖Complex.exp (-z * (x : ℂ))‖ₑ ∂μ < ⊤
  simp only [hENorm]
  have hAE : ∀ᵐ x ∂μ, x ∈ Ici (0 : ℝ) := by
    rw [ae_iff]
    change μ {x : ℝ | ¬ 0 ≤ x} = 0
    convert hNeg using 2
    ext x
    exact not_le
  rw [← Measure.restrict_eq_self_of_ae_mem hAE, ← hJ,
    lintegral_iUnion (fun _ => measurableSet_Ico) hDisj f]
  let q := Real.exp (-z.re)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz)
  have hPow (n : ℕ) : Real.exp (-z.re * n) = q ^ n := by
    rw [mul_comm, Real.exp_nat_mul]
  let b (n : ℕ) := C * ((n : ℝ) + 1)^d * q^n
  have hTerm (n : ℕ) : ∫⁻ x in J n, f x ∂μ ≤ ENNReal.ofReal (b n) := by
    have hSub (x : ℝ) (hx : x ∈ J n) : f x ≤ ENNReal.ofReal (q ^ n) := by
      rw [← hPow]
      apply ENNReal.ofReal_le_ofReal
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.1 (neg_nonpos.mpr hz.le))
    calc
      _ ≤ ∫⁻ x in J n, ENNReal.ofReal (q ^ n) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := μ) (show MeasurableSet (J n) from measurableSet_Ico)]
          with x hx
        exact hSub x hx
      _ = ENNReal.ofReal (q ^ n) * μ (J n) := by simp
      _ ≤ ENNReal.ofReal (q ^ n) * ENNReal.ofReal (C * ((n : ℝ) + 1)^d) := by
        have hIn : J n ⊆ Icc 0 ((n : ℝ) + 1) := fun _ hx =>
          ⟨(Nat.cast_nonneg n).trans hx.1,hx.2.le⟩
        exact mul_le_mul' le_rfl ((measure_mono hIn).trans (hMass n))
      _ = ENNReal.ofReal (b n) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hq.le n),mul_comm]
  have hGeom : Summable (fun n : ℕ => (n : ℝ)^d * q^n) :=
    summable_pow_mul_geometric_of_norm_lt_one d hq₁
  have hShift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ)^d * q^(n + 1)) :=
    (summable_nat_add_iff 1).mpr hGeom
  have hB : Summable b := by
    apply (hShift.mul_left (C / q)).congr
    intro n
    dsimp only [b]
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hq.ne']
  exact (ENNReal.tsum_le_tsum hTerm).trans_lt hB.tsum_ofReal_lt_top

end WP.V5.Stage1.RegularizedHeat
