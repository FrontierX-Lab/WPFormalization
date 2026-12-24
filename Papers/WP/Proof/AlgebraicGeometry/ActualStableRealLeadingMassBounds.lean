import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMassIdentity

/-! Uniform domination in one or two positive cuff variables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

namespace MassIdentity

theorem control_one (h : MassIdentity) (g : ℕ) (L : List ℝ)
    (hp : ∀ x ∈ L, 0 ≤ x) : Controlled ray id (fun r t => sheet g r (t :: L)) := by
  let I := WP.degreeTuples g (L.length + 1)
  let f (d : Fin (L.length + 1) → ℕ) (r t : ℝ) :=
    piece g d r * block (List.ofFn d) (t :: L)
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
      exact Continuous.aestronglyMeasurable (by fun_prop)) hi _ (piece_le g d)
  intro r hr
  filter_upwards [ray_pos] with t ht
  exact (sheet_eq h g _ r hr (t :: L) rfl (by simp) (by simpa [ht.le] using hp)).symm

theorem control_two (h : MassIdentity) (g : ℕ) (L : List ℝ)
    (hp : ∀ x ∈ L, 0 ≤ x) :
    Controlled quadrant total (fun r t => sheet g r (t.1 :: t.2 :: L)) := by
  let I := WP.degreeTuples g (L.length + 1 + 1)
  let f (d : Fin (L.length + 1 + 1) → ℕ) (r : ℝ) (t : ℝ × ℝ) :=
    piece g d r * block (List.ofFn d) (t.1 :: t.2 :: L)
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
      exact Continuous.aestronglyMeasurable (by fun_prop)) hi _ (piece_le g d)
  intro r hr
  filter_upwards [quadrant_pos] with t ht
  exact (sheet_eq h g _ r hr (t.1 :: t.2 :: L) rfl (by simp)
    (by simpa [ht.1.le, ht.2.le] using hp)).symm


end MassIdentity

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
