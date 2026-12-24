import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstRise
import Mathlib.MeasureTheory.Integral.Pi

/-! Independent moment cutoffs as a signed superposition of short joint sublevels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open Filter MeasureTheory Set Physical.Weak Drop.MeasuredCut

theorem moment_layer {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (k : ℕ) :
    (∫ z in Ioc (0 : ℝ) (3 * s), (Ioi x).indicator
      (fun z => -iteratedDeriv (k + 2) (rise s) z) z) =
    iteratedDeriv (k + 1) (rise s) x := by
  rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, sup_eq_right.mpr hx]
  by_cases h : x ≤ 3 * s
  · have hd := order_rise_smooth s (k + 1)
    rw [integral_neg, ← intervalIntegral.integral_of_le h, iteratedDeriv_succ,
      intervalIntegral.integral_deriv_eq_sub (fun z _ => hd.differentiable one_ne_zero z)
        ((hd.continuous_deriv le_rfl).intervalIntegrable _ _),
      order_rise_off hs (by simp) k, zero_sub, neg_neg]
  rw [Ioc_eq_empty_of_le (le_of_not_ge h), setIntegral_empty,
    order_rise_off hs (fun hz => h hz.2.le) k]

variable {q : ℕ}

def momentBox (s : Fin q → ℝ) : Set (Fin q → ℝ) :=
  univ.pi (fun i => Ioc (0 : ℝ) (3 * s i))

def momentKernel (k : Fin q → ℕ) (s z : Fin q → ℝ) : ℝ :=
  ∏ i, -iteratedDeriv (k i + 2) (rise (s i)) (z i)

theorem moment_box_measure (s : Fin q → ℝ) :
    (volume : Measure (Fin q → ℝ)).restrict (momentBox s) =
      Measure.pi (fun i => volume.restrict (Ioc (0 : ℝ) (3 * s i))) :=
  Measure.restrict_pi_pi (fun _ : Fin q => (volume : Measure ℝ)) _

theorem moment_kernel_integrable (k : Fin q → ℕ) (s : Fin q → ℝ) :
    IntegrableOn (momentKernel k s) (momentBox s) := by
  rw [IntegrableOn, moment_box_measure]
  exact Integrable.fintype_prod (f := fun i z => -iteratedDeriv (k i + 2) (rise (s i)) z)
    (fun i => (order_rise_smooth (s i) (k i + 2)).continuous.neg.integrableOn_Ioc)

theorem moment_layers (k : Fin q → ℕ) {s x : Fin q → ℝ}
    (hs : ∀ i, 0 < s i) (hx : ∀ i, 0 ≤ x i) :
    (∫ z in momentBox s, {z : Fin q → ℝ | ∀ i, x i < z i}.indicator (momentKernel k s) z) =
      ∏ i, iteratedDeriv (k i + 1) (rise (s i)) (x i) := by
  let f (i : Fin q) := (Ioi (x i)).indicator
    (fun z => -iteratedDeriv (k i + 2) (rise (s i)) z)
  have he (z : Fin q → ℝ) :
      {z : Fin q → ℝ | ∀ i, x i < z i}.indicator (momentKernel k s) z = ∏ i, f i (z i) := by
    by_cases h : ∀ i, x i < z i
    · rw [indicator_of_mem (show z ∈ {z : Fin q → ℝ | ∀ i, x i < z i} from h)]
      exact Finset.prod_congr rfl fun i _ =>
        (indicator_of_mem (show z i ∈ Ioi (x i) from h i)
          (fun z => -iteratedDeriv (k i + 2) (rise (s i)) z)).symm
    rw [indicator_of_notMem (show z ∉ {z : Fin q → ℝ | ∀ i, x i < z i} from h)]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (indicator_of_notMem (show z i ∉ Ioi (x i) from hi) _)).symm
  simp_rw [he]
  rw [moment_box_measure, integral_fintype_prod_eq_prod f]
  exact Finset.prod_congr rfl fun i _ => moment_layer (hs i) (hx i) (k i)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
