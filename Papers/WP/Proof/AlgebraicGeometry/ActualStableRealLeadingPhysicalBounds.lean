import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingScaled

/-! Polynomial volume bounds on the one- and two-cuff domains. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

theorem D_integrable (k : ℕ) :
    Integrable (fun t => D k t * exp (-t)) ray := by
  have hh : IntegrableOn (fun x : ℝ => x ^ (2 * k + 1) * exp (-x)) (Set.Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_rpow (s := ((2 * k + 1 : ℕ) : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1)]) (show (0 : ℝ) < 1 by norm_num)
  simpa only [D, div_mul_eq_mul_div] using
    (show Integrable _ ray from hh).div_const (↑(2 * k + 1).factorial : ℝ)

theorem ray_pos : ∀ᵐ t ∂ray, 0 < t := ae_restrict_mem measurableSet_Ioi

theorem quadrant_pos : ∀ᵐ t ∂quadrant, 0 < t.1 ∧ 0 < t.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ray_pos,
    Measure.quasiMeasurePreserving_snd.ae ray_pos] with z hz hz' using ⟨hz, hz'⟩

theorem control_one (h : PhysicalApproximation) (g : ℕ) (L : List ℝ)
    (hp : ∀ x ∈ L, 0 ≤ x) : Controlled ray id (fun r t => sheet g r (t :: L)) := by
  let I := WP.degreeTuples g (L.length + 1)
  let f (d : Fin (L.length + 1) → ℕ) (r t : ℝ) :=
    part h g d r * block (List.ofFn d) (t :: L)
  apply Controlled.congr (f := fun r t => ∑ d ∈ I, f d r t)
  · refine Controlled.sum I f fun d _ => ?_
    let R := block (List.ofFn fun i => d (Fin.succ i)) L
    have hi : Integrable (fun t => block (List.ofFn d) (t :: L) * exp (-id t)) ray := by
      simp only [List.ofFn_succ, block_cons, id_eq]
      apply ((D_integrable (d 0)).mul_const R).congr
      filter_upwards with t
      exact mul_right_comm _ _ _
    exact Controlled.term id _ _ (by
      simp only [List.ofFn_succ, block_cons]
      exact Continuous.aestronglyMeasurable (by fun_prop)) hi _ (part_le h g d)
  intro r hr
  filter_upwards [ray_pos] with t ht
  exact (sheet_eq h g _ r hr (t :: L) rfl (by simpa [ht.le] using hp)).symm

theorem control_two (h : PhysicalApproximation) (g : ℕ) (L : List ℝ)
    (hp : ∀ x ∈ L, 0 ≤ x) :
    Controlled quadrant total (fun r t => sheet g r (t.1 :: t.2 :: L)) := by
  let I := WP.degreeTuples g (L.length + 1 + 1)
  let f (d : Fin (L.length + 1 + 1) → ℕ) (r : ℝ) (t : ℝ × ℝ) :=
    part h g d r * block (List.ofFn d) (t.1 :: t.2 :: L)
  apply Controlled.congr (f := fun r t => ∑ d ∈ I, f d r t)
  · refine Controlled.sum I f fun d _ => ?_
    let R := block (List.ofFn fun i : Fin L.length => d (Fin.succ i).succ) L
    have hi : Integrable
        (fun t => block (List.ofFn d) (t.1 :: t.2 :: L) * exp (-total t)) quadrant := by
      simp only [List.ofFn_succ, block_cons, total, neg_add, exp_add]
      apply (((D_integrable (d 0)).mul_prod (D_integrable (d (Fin.succ 0)))).mul_const R).congr
      filter_upwards with t
      unfold R
      ring
    exact Controlled.term total _ _ (by
      simp only [List.ofFn_succ, block_cons]
      exact Continuous.aestronglyMeasurable (by fun_prop)) hi _ (part_le h g d)
  intro r hr
  filter_upwards [quadrant_pos] with t ht
  exact (sheet_eq h g _ r hr (t.1 :: t.2 :: L) rfl
    (by simpa [ht.1.le, ht.2.le] using hp)).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
