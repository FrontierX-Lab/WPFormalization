import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingGapDilation

/-! The degree of the actual one-cuff contribution under a common dilation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

def rawCuff (g j : ℕ) (x : ℝ) (L : List ℝ) :=
  L[j]! *
    ∫ t, fourMarkedBoundaryGap x L[j]! t * mass g (t :: L.eraseIdx j) ∂ray

theorem rawCuff_dilate (h : PhysicalApproximation) (g : ℕ) (hg : 2 ≤ g)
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

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
