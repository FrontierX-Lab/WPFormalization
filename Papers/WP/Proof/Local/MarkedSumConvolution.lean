import Papers.WP.Proof.Local.MarkedSumMeasure

/-! An exponential bound for the even moments of a finite convolution. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.SpatialSum

def law : List (Measure ℝ) → Measure ℝ
  | [] => Measure.dirac 0
  | μ :: l => law l ∗ μ

theorem law_prob {l : List (Measure ℝ)} (h : ∀ μ ∈ l, IsProbabilityMeasure μ) :
    IsProbabilityMeasure (law l) := by
  induction l with
  | nil => rw [law]; infer_instance
  | cons μ l ih =>
    have := h μ (List.mem_cons_self)
    have := ih fun ν hν => h ν (List.mem_cons_of_mem _ hν)
    rw [law]
    infer_instance

theorem law_char {l : List (Measure ℝ)} (h : ∀ μ ∈ l, IsProbabilityMeasure μ) (t : ℝ) :
    charFun (law l) t = (l.map fun μ => charFun μ t).prod := by
  induction l with
  | nil => simp [law]
  | cons μ l ih =>
    have := h μ List.mem_cons_self
    have hp := fun ν (hν : ν ∈ l) => h ν (List.mem_cons_of_mem _ hν)
    have := law_prob hp
    rw [law,charFun_conv,ih hp,List.map_cons,List.prod_cons,mul_comm]

theorem law_potential {n : ℕ} (hn : Even (n + 2)) {l : List (Measure ℝ)}
    (h : ∀ μ ∈ l, Controlled n μ) :
    (∫⁻ x, potential n x ∂law l) ≤ ENNReal.ofReal
      (Real.exp (2 ^ (n+2) * (l.map (cost n)).sum)) := by
  have hm : Measurable (potential n) := by unfold potential; fun_prop
  induction l with
  | nil =>
    rw [law,lintegral_dirac' _ hm]
    simp [potential]
  | cons μ l ih =>
    have hc := h μ List.mem_cons_self
    have := hc.prob
    have htail := ih fun ν hν => h ν (List.mem_cons_of_mem _ hν)
    rw [law,Measure.lintegral_conv hm,List.map_cons,List.sum_cons,add_comm (cost n μ),
      mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine (lintegral_mono (fun x => potential_step hn hc x)).trans ?_
    rw [lintegral_mul_const _ hm]
    exact mul_le_mul_left htail _

end WP.V5.Brownian.BC.OrdinaryOffspring.SpatialSum
