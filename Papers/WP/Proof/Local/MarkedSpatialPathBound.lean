import Papers.WP.Proof.Local.MarkedSpatialSlotLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCOrdinaryBoundedVarianceConcentration

/-! Exponential testing on all the actual vertices in one generation.
No independence between paths or between siblings is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

inductive Reaches : MarkedSpatialShape → List Slot → Prop
  | here (s : MarkedSpatialShape) : Reaches s []
  | next {m : ℕ × ℕ} {q : Fin m.1 → MarkedSpatialShape} (i : Fin m.1)
      {p : List Slot} : Reaches (q i) p → Reaches (.node m q) (⟨m,i⟩ :: p)

theorem Reaches.le_generation {s : MarkedSpatialShape} {p : List Slot}
    (h : Reaches s p) (F : Slot → ℝ≥0∞) :
    (p.map F).prod ≤ generation (fun m i => F ⟨m,i⟩) p.length s := by
  induction h with
  | here => simp [generation]
  | @next m q i p _ ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,generation]
    exact (mul_le_mul' le_rfl ih).trans
      (Finset.single_le_sum (f := fun j => F ⟨m,j⟩ *
        generation (fun a b => F ⟨a,b⟩) p.length (q j))
        (fun _ _ => bot_le) (Finset.mem_univ i))

def hit (d : ℕ) (P : List Slot → Prop) : Set (List (ℕ × ℕ)) :=
  {w | ∃ s : MarkedSpatialShape, s.code = w ∧ ∃ p, Reaches s p ∧ p.length = d ∧ P p}

theorem hit_product_le (F : Slot → ℝ≥0∞) (d : ℕ) (a : ℝ≥0∞) :
    a * originalOrdinaryMarkedWordLaw (hit d (fun p => a ≤ (p.map F).prod)) ≤
      (∫⁻ z, F z ∂slotLaw)^d := by
  let G := generation (fun m i => F ⟨m,i⟩) d
  rw [slotLaw_integral, ← weight_generation]
  apply le_trans _ (mul_meas_ge_le_lintegral₀
    (μ := originalOrdinaryMarkedWordLaw) (measurable_of_countable (liftWeight G)).aemeasurable a)
  apply mul_le_mul' le_rfl
  apply measure_mono
  rintro _ ⟨s,rfl,p,hp,rfl,ha⟩
  change a ≤ liftWeight G s.code
  rw [liftWeight_code]
  exact ha.trans (hp.le_generation F)

private theorem list_exp (p : List Slot) (t : ℝ) (X : Slot → ℝ) :
    (p.map (fun z => ENNReal.ofReal (Real.exp (t * X z)))).prod =
      ENNReal.ofReal (Real.exp (t * (p.map X).sum)) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih]
    rw [mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem hit_upper_le (d : ℕ) (X : Slot → ℝ) (L t a : ℝ)
    (hB : ∀ᵐ z ∂slotLaw, |X z| ≤ L) (hMean : (∫ z, X z ∂slotLaw) = 0)
    (ht : 0 ≤ t) (hTime : t * L ≤ 1) :
    originalOrdinaryMarkedWordLaw (hit d (fun p => a ≤ (p.map X).sum)) ≤
      ENNReal.ofReal (Real.exp (-t*a + d * (t^2 * ∫ z, (X z)^2 ∂slotLaw))) := by
  obtain ⟨hi,hv⟩ := centered_bounded_mgf_le_variance slotLaw X
    (measurable_of_countable _) L t hB hMean (by rwa [abs_of_nonneg ht])
  let F (z : Slot) := ENNReal.ofReal (Real.exp (t * X z))
  let V := t^2 * ∫ z, (X z)^2 ∂slotLaw
  have hF : (∫⁻ z, F z ∂slotLaw) ≤ ENNReal.ofReal (Real.exp V) := by
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hv
  let A := ENNReal.ofReal (Real.exp (t*a))
  have hA : 0 < A := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  apply (ENNReal.mul_le_mul_iff_right hA.ne' ENNReal.ofReal_ne_top).mp
  apply le_trans _ ((hit_product_le F d A).trans (pow_le_pow_left' hF d) |>.trans ?_)
  · apply mul_le_mul' le_rfl
    apply measure_mono
    rintro w ⟨s,hs,p,hp,hd,ha⟩
    refine ⟨s,hs,p,hp,hd,?_⟩
    dsimp only [F,A]
    rw [list_exp]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha ht))
  · rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    unfold V
    exact le_of_eq (by congr 2; ring)

theorem hit_abs_le (d : ℕ) (X : Slot → ℝ) (L t a : ℝ)
    (hB : ∀ᵐ z ∂slotLaw, |X z| ≤ L) (hMean : (∫ z, X z ∂slotLaw) = 0)
    (ht : 0 ≤ t) (hTime : t * L ≤ 1) :
    originalOrdinaryMarkedWordLaw (hit d (fun p => a ≤ |(p.map X).sum|)) ≤
      2 * ENNReal.ofReal (Real.exp (-t*a + d * (t^2 * ∫ z, (X z)^2 ∂slotLaw))) := by
  have hN := hit_upper_le d (fun z => -X z) L t a (by simpa using hB)
    (by rw [integral_neg,hMean,neg_zero]) ht hTime
  simp only [neg_sq] at hN
  rw [two_mul]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add (hit_upper_le d X L t a hB hMean ht hTime) hN))
  rintro w ⟨s,hs,p,hp,hd,ha⟩
  rcases le_abs.mp ha with h|h
  · exact Or.inl ⟨s,hs,p,hp,hd,h⟩
  · refine Or.inr ⟨s,hs,p,hp,hd,?_⟩
    change a ≤ (p.map (fun z => -X z)).sum
    have hn (u : List Slot) : (u.map (fun z => -X z)).sum = -(u.map X).sum := by
      induction u with
      | nil => simp
      | cons z u ih => simp only [List.map_cons,List.sum_cons,ih,neg_add]
    rw [hn]
    exact h

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
