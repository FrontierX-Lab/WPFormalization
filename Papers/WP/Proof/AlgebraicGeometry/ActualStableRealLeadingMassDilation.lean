import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMassBounds

/-! Rescale the physical cuff integrals using strict length data. -/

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

theorem flow_integrable (h : MassIdentity) (g : ℕ) (r : ℝ) (hr : 2 ≤ r)
    (q : ℝ) (L : List ℝ) (hp : ∀ t ∈ L, 0 ≤ t) :
    Integrable (fun t => kernel r q t * sheet g r (t :: L)) ray := by
  obtain ⟨B, hB, hf⟩ := control_one h g L hp
  refine (hB.const_mul (exp q + exp (-q))).mono' ?_ ?_
  · have hm : Measurable (kernel r q) := by unfold kernel soft; fun_prop
    exact hm.aestronglyMeasurable.mul (hf r hr).1
  filter_upwards [(hf r hr).2] with z hz
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_right (kernel_bound hr q _) (abs_nonneg _)).trans ?_
  rw [mul_assoc, mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

theorem rawCuff_dilate (h : MassIdentity) (g : ℕ) (hg : 2 ≤ g)
    (j : ℕ) (x r : ℝ) (hr : 2 ≤ r) (L : List ℝ) (hp : ∀ t ∈ L, 0 ≤ t)
    (hj : j < L.length) :
    rawCuff g j (r * x) (dilate r L) = r ^ degree g (L.length + 1) * cuff g j r x L := by
  have hp' : ∀ t ∈ L.eraseIdx j, 0 ≤ t :=
    fun t ht => hp t (List.mem_of_mem_eraseIdx ht)
  have hl : (L.eraseIdx j).length + 1 = L.length := by
    rw [List.length_eraseIdx_of_lt hj, Nat.sub_add_cancel (by omega)]
  have ht (t : ℝ) : mass g (r * t :: dilate r (L.eraseIdx j)) =
      r ^ degree g L.length * sheet g r (t :: L.eraseIdx j) := by
    have H := mass_dilate g (t :: L.eraseIdx j) r hr
    rw [List.length_cons, hl] at H
    exact H
  have he : (dilate r L)[j]! = r * L[j]! := by
    simp only [dilate, List.length_map, hj, getElem!_pos, List.getElem_map]
  have hd : degree g (L.length + 1) = 3 + degree g L.length := by
    unfold degree WP.dimension
    omega
  have hr' : 0 < r := by linarith
  rw [rawCuff, he, dilate_erase, ray_dilate r hr', cuff, flow, flow,
    ← integral_add (flow_integrable h g r hr _ _ hp') (flow_integrable h g r hr _ _ hp'),
    hd, pow_add, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with t
  rw [ht, physical_kernel r hr']
  ring

theorem rawPieces_dilate (h : MassIdentity) (g : ℕ) (hg : 2 ≤ g)
    (x r : ℝ) (hr : 2 ≤ r) (L : List ℝ) (hp : ∀ t ∈ L, 0 ≤ t) :
    rawPieces g (r * x) (dilate r L) = r ^ degree g (L.length + 1) * pieces g r x L := by
  have hl : (dilate r L).length = L.length := List.length_map _
  rw [rawPieces, hl, rawLoop_dilate _ hg _ _ hr, pieces, mul_add, mul_add]
  congr 1
  · congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj =>
        rawCuff_dilate h g hg j x r hr L hp (Finset.mem_range.mp hj)
    · ring
  · rw [mul_left_comm (r ^ _) (1 / 2 : ℝ), Finset.mul_sum _ _ (r ^ _)]
    refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ =>
      rawParts_dilate g k hg (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) _ x r hr L


end MassIdentity

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
