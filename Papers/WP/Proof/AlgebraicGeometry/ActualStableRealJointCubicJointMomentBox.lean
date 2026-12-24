import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointMomentPower

/-! Evaluate the successive length integrals of one divided monomial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology

variable {g n m : ℕ}

def lengthPower (d : Fin n → ℕ) (L : Fin n → ℝ) : ℝ :=
  ∏ i, momentPower (d i) (L i ^ 2 / 2)

private def residualPower (d : Fin n → ℕ) (q : List (Fin n × ℝ)) (L : Fin n → ℝ) : ℝ :=
  ∏ i, if i ∈ q.map Prod.fst then 1 else momentPower (d i) (L i ^ 2 / 2)

private theorem residual_update (d : Fin n → ℕ) (q : List (Fin n × ℝ))
    (L : Fin n → ℝ) {i : Fin n} (hi : i ∉ q.map Prod.fst) (x R : ℝ) :
    residualPower d q (update L i x) =
      residualPower d ((i,R)::q) L * momentPower (d i) (x ^ 2 / 2) := by
  unfold residualPower
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  simp only [List.map_cons, List.mem_cons, hi, update_self, ite_false, true_or, ite_true, mul_one]
  refine congrArg (· * _) (Finset.prod_congr rfl fun j hj => ?_)
  have h := (Finset.mem_erase.mp hj).1
  simp only [h, false_or, update_of_ne h]

private theorem box_power (d : Fin n → ℕ) (c : ℝ) (q : List (Fin n × ℝ))
    (hd : (q.map Prod.fst).Nodup) (L : Fin n → ℝ) :
    boxIntegral (fun L => c * lengthPower d L) q L =
      c * residualPower d q L *
        (q.map fun a => momentPower (d a.1 + 1) (a.2 ^ 2 / 2)).prod := by
  induction q generalizing L with
  | nil => simp [boxIntegral, lengthPower, residualPower]
  | cons a q ih =>
    obtain ⟨i,R⟩ := a
    rw [List.map_cons, List.nodup_cons] at hd
    rw [boxIntegral, List.map_cons, List.prod_cons]
    simp_rw [ih hd.2, residual_update d q L hd.1 _ R, ← mul_assoc c]
    simp_rw [mul_right_comm (c * residualPower d ((i,R)::q) L) (momentPower (d i) _)]
    rw [power_length_integral]
    ring

def axisOutside (p : Fin m ↪ Fin n) (d : Fin n → ℕ) : ℝ :=
  ∏ i, if i ∈ Set.range p then 1 else momentPower (d i) 0

def momentLabels (p : Fin m ↪ Fin n) (z : Fin m → ℝ) :=
  List.ofFn fun i => (p i, Real.sqrt (2 * z i))

theorem box_axis_power (p : Fin m ↪ Fin n) (d : Fin n → ℕ) (c : ℝ)
    {z : Fin m → ℝ} (hz : ∀ i, 0 ≤ z i) :
    boxIntegral (fun L => c * lengthPower d L) (momentLabels p z) 0 =
      c * axisOutside p d * ∏ i, momentPower (d (p i) + 1) (z i) := by
  have hd : ((momentLabels p z).map Prod.fst).Nodup := by
    rw [momentLabels, List.map_ofFn]
    exact List.nodup_ofFn_ofInjective p.injective
  rw [box_power d c _ hd, residualPower, momentLabels, List.map_ofFn, List.map_ofFn,
    List.prod_ofFn]
  refine congrArg₂ (· * ·) (congrArg (c * ·) ?_) ?_
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [List.mem_ofFn, Set.mem_range]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [comp_apply, Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hz i))]
    ring_nf

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
