import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The actual integer translates in an opposite-side cylinder kernel
have a uniform power bound in the inverse-waist parameter. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private theorem quadratic_kernel_lattice_point (L r x : ℝ) (hL : 0 < L) (hr : 0 ≤ r) :
    (L ^ 2 + x ^ 2) ^ (-r) ≤ (2 : ℝ) ^ r * (L + |x|) ^ (-(2 * r)) := by
  have hA : 0 < L + |x| := hL.trans_le (le_add_of_nonneg_right (abs_nonneg _))
  have hSq : 0 < (L + |x|) ^ 2 / 2 := by positivity
  have hLe : (L + |x|) ^ 2 / 2 ≤ L ^ 2 + x ^ 2 := by
    nlinarith only [sq_nonneg (L - |x|), sq_abs x]
  calc
    _ ≤ ((L + |x|) ^ 2 / 2) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos hSq hLe (neg_nonpos.mpr hr)
    _ = _ := by
      rw [Real.div_rpow (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast_mul hA.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
      congr 2
      push_cast
      ring

/-- Uniformly in the choice of angular representative, the infinite
lattice sum has the inverse-waist decay on the opposite side. -/
theorem shifted_quadratic_lattice_majorant (r : ℝ) (hr : 1 / 2 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L θ : ℝ), 1 ≤ L → θ ∈ Icc 0 1 →
      Summable (fun n : ℤ => (L ^ 2 + ((n : ℝ) + θ) ^ 2) ^ (-r)) ∧
        (∑' n : ℤ, (L ^ 2 + ((n : ℝ) + θ) ^ 2) ^ (-r)) ≤ C * L ^ (1 - 2 * r) := by
  let C := 2 * (2 : ℝ) ^ r * (1 + (2 * r - 1)⁻¹)
  have hR : 0 < 2 * r - 1 := by linarith
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro L θ hL hθ
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let g (x : ℝ) := (L + x) ^ (-(2 * r))
  have hPre : (fun x : ℝ => L + x) ⁻¹' Ioi L = Ioi (0 : ℝ) := by
    ext x
    simp
  have hMP : MeasurePreserving (fun x : ℝ => L + x) (volume.restrict (Ioi 0))
      (volume.restrict (Ioi L)) := by
    rw [← hPre]
    exact (measurePreserving_add_left volume L).restrict_preimage measurableSet_Ioi
  have hP : -(2 * r) < -1 := by linarith
  have hG : IntegrableOn g (Ioi 0) :=
    hMP.integrable_comp_of_integrable (integrableOn_Ioi_rpow_of_lt hP hLp)
  have hInt : (∫ x in Ioi (0 : ℝ), g x) = L ^ (1 - 2 * r) * (2 * r - 1)⁻¹ := by
    calc
      _ = ∫ x in Ioi L, x ^ (-(2 * r)) := hMP.integral_comp (measurableEmbedding_addLeft L) _
      _ = _ := by
        have hInv : (1 - 2 * r)⁻¹ = -(2 * r - 1)⁻¹ := by
          rw [show 1 - 2 * r = -(2 * r - 1) by ring,inv_neg]
        rw [integral_Ioi_rpow_of_lt hP hLp,show -(2 * r) + 1 = 1 - 2 * r by ring,
          div_eq_mul_inv,hInv]
        ring
  have hAnti : AntitoneOn g (Ici 0) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg hLp (show 0 ≤ x from hx))
      (add_le_add_right hxy L) (by linarith)
  have hN : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x := fun x hx =>
    Real.rpow_nonneg (add_pos hLp (show 0 < x from hx)).le _
  have hSummable := hAnti.summable_of_integrableOn_Ioi_zero hG hN
  have hG₀ : g 0 ≤ L ^ (1 - 2 * r) := by
    dsimp only [g]
    rw [add_zero]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hSumG : (∑' n : ℕ, g n) ≤ L ^ (1 - 2 * r) * (1 + (2 * r - 1)⁻¹) :=
    (hAnti.tsum_le_integral hG hN).trans (by rw [hInt,mul_add,mul_one]; exact add_le_add hG₀ le_rfl)
  let f (n : ℤ) := (L ^ 2 + ((n : ℝ) + θ) ^ 2) ^ (-r)
  let w (n : ℕ) := (2 : ℝ) ^ r * g n
  have hw : Summable w := hSummable.mul_left _
  have hf (n : ℤ) : 0 ≤ f n := Real.rpow_nonneg (by positivity) _
  have hDom (n : ℤ) (m : ℕ) (hm : (m : ℝ) ≤ |(n : ℝ) + θ|) : f n ≤ w m :=
    (quadratic_kernel_lattice_point L r ((n : ℝ) + θ) hLp (by linarith)).trans
      (mul_le_mul_of_nonneg_left
        (hAnti (Set.mem_Ici.mpr (Nat.cast_nonneg m))
          (Set.mem_Ici.mpr (abs_nonneg ((n : ℝ) + θ))) hm) (Real.rpow_nonneg (by norm_num) _))
  have hDom₁ (m : ℕ) : f (m : ℤ) ≤ w m := hDom _ _ (by
    rw [Int.cast_natCast,abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) hθ.1)]
    exact le_add_of_nonneg_right hθ.1)
  have hDom₂ (m : ℕ) : f (-((m : ℤ) + 1)) ≤ w m := hDom _ _ (by
    rw [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_of_nonpos]
    · linarith [hθ.2]
    · linarith [hθ.2,show (0 : ℝ) ≤ m by positivity])
  have hS₁ : Summable (fun n : ℕ => f (n : ℤ)) := hw.of_nonneg_of_le (fun _ => hf _) hDom₁
  have hS₂ : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    hw.of_nonneg_of_le (fun _ => hf _) hDom₂
  refine ⟨hS₁.of_nat_of_neg_add_one hS₂,?_⟩
  change (∑' n : ℤ, f n) ≤ _
  rw [tsum_of_nat_of_neg_add_one hS₁ hS₂]
  have hEst₁ := hS₁.tsum_le_tsum hDom₁ hw
  have hEst₂ := hS₂.tsum_le_tsum hDom₂ hw
  have hW : (∑' n : ℕ, w n) ≤ (2 : ℝ) ^ r * (L ^ (1 - 2 * r) * (1 + (2 * r - 1)⁻¹)) := by
    dsimp only [w]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hSumG (by positivity)
  exact (add_le_add hEst₁ hEst₂).trans <| (add_le_add hW hW).trans_eq (by
    dsimp only [C]
    ring)

end WP.V5.Spectral.SchulzeExact
