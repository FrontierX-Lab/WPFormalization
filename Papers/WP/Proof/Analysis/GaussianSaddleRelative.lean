import Papers.WP.Proof.Analysis.GaussianSaddleIntegrated
import Papers.WP.Proof.Analysis.GaussianSaddleGlobal

/-! The analytic single-saddle expansion has relative order one over the power. -/

noncomputable section
set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology
namespace WP.Analysis

theorem gaussian_saddle_relative_bound {q a : ℝ → ℂ} {B β v : ℝ}
    (hq : Continuous q) (ha : Continuous a) (hβ : 0 < β) (hv : 0 < v)
    (hB : 0 ≤ B) (hAmp : ∀ t ∈ Icc (-Real.pi) Real.pi, ‖a t‖ ≤ B)
    (hDom : ∀ t ∈ Icc (-Real.pi) Real.pi, ‖q t‖ ≤ Real.exp (-β * t ^ 2))
    (R A : ℂ → ℂ) (hR : AnalyticAt ℂ R 0) (hR0 : R 0 = -(v : ℂ) / 2)
    (hExp : ∀ᶠ t : ℝ in 𝓝 0, q t = Complex.exp ((t : ℂ) ^ 2 * R t))
    (hA : AnalyticAt ℂ A 0) (hea : ∀ t : ℝ, a t = A t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖(Real.sqrt (n.succ : ℝ) : ℂ) * (∫ t in (-Real.pi)..Real.pi, a t * q t ^ n.succ) -
        a 0 * (Real.sqrt (2 * Real.pi / v) : ℂ)‖ ≤ C / (n.succ : ℝ) := by
  let γ := min β (v / 4)
  have hγ : 0 < γ := lt_min hβ (by positivity)
  have hγv : γ < v / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨r,hr,hl⟩ := saddle_circle hA hR hR0 hγv
  have hp : ∀ᶠ u : ℝ in 𝓝 0, u ∈ Ioo (-Real.pi) Real.pi :=
    Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos
  obtain ⟨δ,hδ,hnear⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hExp.and hp)
  let d := min δ (r / 2)
  have hd : 0 < d := lt_min hδ (half_pos hr)
  have hbr := min_le_right δ (r / 2)
  have hrd : d ≤ r := hbr.trans (by linarith)
  have haB : ‖a 0‖ ≤ B := hAmp _ ⟨by linarith [Real.pi_pos],Real.pi_pos.le⟩
  have haB' : ‖A 0‖ ≤ B := by simpa only [hea,Complex.ofReal_zero] using haB
  let s (n : ℕ) : ℝ := Real.sqrt (n.succ : ℝ)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.2 (by exact_mod_cast n.succ_pos)
  have hs2 (n : ℕ) : (s n) ^ 2 = (n.succ : ℝ) := Real.sq_sqrt (by positivity)
  let domain (n : ℕ) := Icc (-(Real.pi * s n)) (Real.pi * s n)
  let scaled (n : ℕ) : ℝ → ℂ :=
    (domain n).indicator (fun t => a (t / s n) * q (t / s n) ^ n.succ)
  have hscaled (n : ℕ) : AEStronglyMeasurable (scaled n) volume :=
    (show Continuous (fun t : ℝ => a (t / s n) * q (t / s n) ^ n.succ) by
      fun_prop).aestronglyMeasurable.indicator measurableSet_Icc
  have hIntBound (n : ℕ) (t : ℝ) : ‖scaled n t‖ ≤ B * Real.exp (-β * t ^ 2) := by
    by_cases ht : t ∈ domain n
    · have hbase : t / s n ∈ Icc (-Real.pi) Real.pi := by
        refine ⟨(le_div_iff₀ (hs n)).2 ?_, (div_le_iff₀ (hs n)).2 ht.2⟩
        simpa only [neg_mul] using ht.1
      have hScale : (n.succ : ℝ) * (t / s n) ^ 2 = t ^ 2 := by
        rw [div_pow, ← hs2]
        field_simp [ne_of_gt (hs n)]
      simp only [scaled, indicator_of_mem ht, norm_mul, norm_pow]
      calc
        _ ≤ B * (Real.exp (-β * (t / s n) ^ 2)) ^ n.succ :=
          mul_le_mul (hAmp _ hbase) (pow_le_pow_left₀ (norm_nonneg _) (hDom _ hbase) _)
            (pow_nonneg (norm_nonneg _) _) hB
        _ = _ := by
          rw [← Real.exp_nat_mul]
          congr 2
          linear_combination -β * hScale
    · simp only [scaled, indicator_of_notMem ht, norm_zero]
      positivity
  have hscaleIntegral (n : ℕ) :
      (∫ t : ℝ, scaled n t) = (s n : ℂ) *
        ∫ t in (-Real.pi)..Real.pi, a t * q t ^ n.succ := by
    have hle : -(Real.pi * s n) ≤ Real.pi * s n := by
      linarith [mul_pos Real.pi_pos (hs n)]
    change (∫ t : ℝ, (domain n).indicator (fun t => a (t / s n) * q (t / s n) ^ n.succ) t) = _
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle]
    have hright : Real.pi * s n / s n = Real.pi :=
      mul_div_cancel_right₀ _ (ne_of_gt (hs n))
    simpa only [hright, neg_div, Complex.real_smul] using
      intervalIntegral.integral_comp_div (fun t => a t * q t ^ n.succ)
        (ne_of_gt (hs n)) (a := -(Real.pi * s n)) (b := Real.pi * s n)
  have hGaussian (t : ℝ) :
      Complex.exp ((t : ℂ) ^ 2 * R 0) = (Real.exp (-(v / 2) * t ^ 2) : ℂ) := by
    rw [hR0, Complex.ofReal_exp]
    push_cast
    congr 1
    ring
  have hValue : (∫ t : ℝ, a 0 * Complex.exp ((t : ℂ) ^ 2 * R 0)) =
      a 0 * (Real.sqrt (2 * Real.pi / v) : ℂ) := by
    simp_rw [hGaussian]
    rw [integral_const_mul, integral_complex_ofReal, integral_gaussian]
    congr 2
    ring
  let G (t : ℝ) := a 0 * Complex.exp ((t : ℂ) ^ 2 * R 0)
  have hG (t : ℝ) : ‖G t‖ ≤ B * Real.exp (-γ * t ^ 2) := by
    unfold G
    rw [hGaussian,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul haB
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hγv.le) (sq_nonneg _)))
      (by positivity) hB
  have hiG : Integrable G := by
    have hc : Continuous G := by unfold G; fun_prop
    exact ((integrable_exp_neg_mul_sq hγ).const_mul B).mono'
      hc.aestronglyMeasurable (ae_of_all _ hG)
  let C := 4 * (B + 1) / d ^ 2
  let M := ∫ x : ℝ, x ^ 2 * Real.exp (-γ * x ^ 2)
  refine ⟨|C * M| + 1, by positivity, fun n => ?_⟩
  have hb (t : ℝ) : ‖scaled n t‖ ≤ B * Real.exp (-γ * t ^ 2) := by
    exact (hIntBound n t).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
        (sq_nonneg _))) hB)
  have hi := ((integrable_exp_neg_mul_sq hγ).const_mul B).mono'
    (hscaled n) (ae_of_all _ hb)
  have hf (t : ℝ) (ht : |t / s n| ≤ d) :
      scaled n t = saddleProfile A R t (t / s n : ℝ) := by
    obtain ⟨he,hm⟩ := hnear (show t / s n ∈ Metric.closedBall (0 : ℝ) δ by
      simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using
        ht.trans (min_le_left _ _))
    have hx : t ∈ domain n := by
      refine ⟨?_,((div_lt_iff₀ (hs n)).mp hm.2).le⟩
      simpa only [neg_mul] using ((lt_div_iff₀ (hs n)).mp hm.1).le
    have hC : (n.succ : ℂ) * ((t / s n : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
      have hs' : (n.succ : ℝ) * (t / s n) ^ 2 = t ^ 2 := by
        rw [div_pow, ← hs2]
        field_simp [ne_of_gt (hs n)]
      exact_mod_cast hs'
    simp only [scaled,indicator_of_mem hx,he,hea,saddleProfile,← Complex.exp_nat_mul,
      ← mul_assoc,hC]
  have hg (t : ℝ) : G t = saddleProfile A R t 0 := by
    simp only [G,saddleProfile,hea,Complex.ofReal_zero]
  have hu := saddle_global_even hd hrd hB haB' hb hG hf hg hl hbr
  rw [hs2] at hu
  have hz := integrate_saddle_even hi hiG hγ hu
  rw [← hscaleIntegral,← hValue]
  exact hz.trans (div_le_div_of_nonneg_right
    ((le_abs_self (C * M)).trans (by linarith)) (by positivity))

end WP.Analysis
