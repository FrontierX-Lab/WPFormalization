import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingConvergence

/-! Rescaled physical fixed-length volumes and the bounds on all homogeneous pieces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}

def sheet (g : ℕ) (r : ℝ) (L : List ℝ) :=
  if 2 < 2 * g + L.length then scaled g L.get r else 0

theorem W_unstable (g : ℕ) (L : List ℝ) (hs : ¬ WP.Stable g L.length) :
    W g L = 0 := by
  unfold W
  refine Finset.sum_eq_zero fun d hd => ?_
  have h : ¬ WP.Stable g (d.map Int.ofNat).length := by
    rw [List.length_map, rows_length hd]
    exact hs
  rw [weight, WP.weighted, geometricPsi_vanish _ _ (.inl h), mul_zero, zero_mul]

theorem sheet_limit (h : PhysicalApproximation) (g : ℕ) (L : List ℝ)
    (hL : ∀ x ∈ L, 0 ≤ x) :
    Tendsto (fun r => sheet g r L) atTop (𝓝 (W g L)) := by
  by_cases hs : 2 < 2 * g + L.length
  · simp only [sheet, hs, ↓reduceIte]
    have H := W_limit h hs L.get (fun i => hL _ (L.get_mem i))
    rw [List.ofFn_get] at H
    exact H
  simp only [sheet, hs, ↓reduceIte, W_unstable g L hs]
  exact tendsto_const_nhds

def part (h : PhysicalApproximation) (g : ℕ) (d : Fin n → ℕ) (r : ℝ) :=
  geometricBracket (physicalClasses h g n) d / 4 ^ (∑ i, d i) /
    r ^ (2 * (WP.dimension g n - ∑ i, d i))

theorem part_le (h : PhysicalApproximation) (g : ℕ) (d : Fin n → ℕ)
    (r : ℝ) (hr : 2 ≤ r) : |part h g d r| ≤ |part h g d 1| := by
  rw [part, part, one_pow, div_one, abs_div, abs_pow]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ (le_trans (by linarith) (le_abs_self r)))

theorem sheet_eq (h : PhysicalApproximation) (g n : ℕ) (r : ℝ) (hr : 2 ≤ r)
    (L : List ℝ) (hl : L.length = n) (hL : ∀ x ∈ L, 0 ≤ x) :
    sheet g r L = ∑ d ∈ WP.degreeTuples g n, part h g d r * block (List.ofFn d) L := by
  subst n
  unfold sheet
  split
  next hs =>
    let x := L.get
    have he : List.ofFn x = L := List.ofFn_get L
    have hp : 0 < r := by linarith
    have hx (i : Fin L.length) : 0 ≤ r * x i := mul_nonneg hp.le (hL _ (L.get_mem i))
    rw [scaled, (volume_on_joint_atlas hs _ (physical_atlas h) _ _
      (h.total g _ _ hs hx)).2, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hs := (WP.mem_degreeTuples_iff _ _ _).mp hd
    have ht : 2 * WP.dimension g L.length =
        (∑ i, 2 * d i) + 2 * (WP.dimension g L.length - ∑ i, d i) := by
      rw [← Finset.mul_sum]
      omega
    have hb : block (List.ofFn d) L = ∏ i, D (d i) (x i) :=
      (congrArg (block _) he.symm).trans (block_ofFn d x)
    rw [hb, ht, pow_add]
    simp only [D, mul_pow, pow_succ, Finset.prod_div_distrib,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, part]
    field_simp
    ring
  next hs =>
    symm
    refine Finset.sum_eq_zero fun d _ => ?_
    simp [part, geometricBracket, WP.Stable, hs]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
