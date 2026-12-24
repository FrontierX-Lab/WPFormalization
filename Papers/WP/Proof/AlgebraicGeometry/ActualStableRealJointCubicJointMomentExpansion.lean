import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointMomentBox

/-! Separate the moment variables of a finite divided-power expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology

variable {g n m : ℕ}

private theorem box_sum {I : Type} (S : Finset I) (f : I → (Fin n → ℝ) → ℝ)
    (hf : ∀ i, Continuous (f i)) (q : List (Fin n × ℝ)) (L : Fin n → ℝ) :
    boxIntegral (fun L => ∑ i ∈ S, f i L) q L =
      ∑ i ∈ S, boxIntegral (f i) q L := by
  induction q generalizing L with
  | nil => rfl
  | cons a q ih =>
    obtain ⟨i,R⟩ := a
    simp_rw [boxIntegral, ih, Finset.mul_sum]
    refine intervalIntegral.integral_finsetSum fun j _ => ?_
    have he : Continuous (fun x : ℝ => update L i x) :=
      (cont_update i).comp (continuous_const.prodMk continuous_id)
    exact (continuous_id.mul ((box_cont (hf j) q).comp he)).intervalIntegrable _ _

def boxMoment (f : (Fin n → ℝ) → ℝ) (p : Fin m ↪ Fin n)
    (k : Fin m → ℕ) (s : Fin m → ℝ) :=
  ∫ z in momentBox s, boxIntegral f (momentLabels p z) 0 * momentKernel k s z

def layerPower (j r : ℕ) (s z : ℝ) :=
  momentPower (j+1) z * -iteratedDeriv (r+2) (rise s) z

theorem box_expansion (S : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℝ)
    (p : Fin m ↪ Fin n) (k : Fin m → ℕ) (s : Fin m → ℝ) :
    boxMoment (fun L => ∑ d ∈ S, c d * lengthPower d L) p k s =
      ∑ d ∈ S, c d * axisOutside p d * ∏ i,
        ∫ z in Ioc (0 : ℝ) (3 * s i), layerPower (d (p i)) (k i) (s i) z := by
  let f (d : Fin n → ℕ) (i : Fin m) := layerPower (d (p i)) (k i) (s i)
  have hc (d : Fin n → ℕ) (i : Fin m) : Continuous (f d i) :=
    Continuous.mul (by unfold momentPower; fun_prop)
      (order_rise_smooth (s i) (k i + 2)).continuous.neg
  have he (z : Fin m → ℝ) (hz : z ∈ momentBox s) :
      boxIntegral (fun L => ∑ d ∈ S, c d * lengthPower d L) (momentLabels p z) 0 *
        momentKernel k s z =
      ∑ d ∈ S, c d * axisOutside p d * ∏ i, f d i (z i) := by
    rw [box_sum S (fun d L => c d * lengthPower d L)
      (by intro; unfold lengthPower momentPower; fun_prop), Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [box_axis_power p d _ (fun i => (hz i (mem_univ i)).1.le), mul_assoc,
      momentKernel, ← Finset.prod_mul_distrib]
    rfl
  unfold boxMoment
  have hms : MeasurableSet (momentBox s) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  rw [setIntegral_congr_fun hms he,
    moment_box_measure, integral_finsetSum]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod (f d)]
  intro d _
  exact (Integrable.fintype_prod (f := f d)
    (fun i => (hc d i).integrableOn_Ioc)).const_mul _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
