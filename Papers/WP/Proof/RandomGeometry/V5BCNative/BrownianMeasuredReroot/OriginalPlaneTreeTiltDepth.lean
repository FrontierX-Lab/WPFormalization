import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTiltMass

/-! The excess of the tilted finite sum is bounded by the difference of the
two barriers. An estimate uniform in the truncation suffices. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

private theorem base_total (n : ℕ) (x : ℤ) : 0 ≤ total atom n x ∧ total atom n x ≤ base x := by
  have hn (n : ℕ) (x : ℤ) : 0 ≤ total atom n x :=
    Finset.sum_nonneg fun t _ => (mass_bounds 0 t x).1
  refine ⟨hn _ _, ?_⟩
  induction n generalizing x with
  | zero => simpa [total, trees] using base_nonneg x
  | succ n ih =>
    conv_rhs => rw [← base_recursion x]
    rw [total_recursion]
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul (Finset.sum_le_sum fun _ _ => ih _) (ih x) (hn n _)
        (Finset.sum_nonneg fun _ _ => base_nonneg _)) (by norm_num)) _

private theorem prod_change {u v a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ c) (hbd : b ≤ d)
    (hu : a ≤ u) (hv : b ≤ v)
    {f g : ℝ} (hf : u - a ≤ f - c) (hg : v - b ≤ g - d) :
    u * v - a * b ≤ f * g - c * d := by
  have hv' : v ≤ g := by linarith
  calc
    _ = (u - a) * v + a * (v - b) := by ring
    _ ≤ (f - c) * g + c * (g - d) :=
      add_le_add (mul_le_mul hf hv' (hb.trans hv) ((sub_nonneg.mpr hu).trans hf))
        (mul_le_mul hab hg (sub_nonneg.mpr hv) (ha.trans hab))
    _ = _ := by ring

theorem total_excess (R n : ℕ) (x : ℤ) :
    total (tilt R) n x - total atom n x ≤ cap x - base x := by
  induction n generalizing x with
  | zero => simpa [total, trees] using (cap_bounds x).1
  | succ n ih =>
    have hle (y : ℤ) : total atom n y ≤ total (tilt R) n y :=
      Finset.sum_le_sum fun t _ => (mass_bounds R t y).2
    have hp (i : Fin 3) := prod_change
      (base_total n (offspring x i)).1 (base_total n x).1
      (base_total n (offspring x i)).2 (base_total n x).2
      (hle (offspring x i)) (hle x) (ih (offspring x i)) (ih x)
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hp i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
    rw [total_recursion, total_recursion]
    linarith only [hsum, base_recursion x, cap_recursion R x]

theorem family_excess (R : ℕ) (F : Finset Forest) (x : ℕ) :
    (∑ t ∈ F, (mass (tilt R) t x - mass atom t x)) ≤
      4 / (((x : ℝ) + 2) * (x + 3)) := by
  let n := F.sup BinaryTree.numNodes + 1
  have hsub : F ⊆ trees n := fun _ ht =>
    mem_trees (Nat.lt_succ_of_le (Finset.le_sup (f := BinaryTree.numNodes) ht))
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun t =>
    mass (tilt R) t x - mass atom t x) fun t _ _ => sub_nonneg.mpr (mass_bounds R t x).2
  apply hle.trans
  rw [Finset.sum_sub_distrib]
  refine (total_excess R n x).trans ?_
  rw [base, ite_eq_left (by omega)]
  push_cast
  linarith only [(cap_bounds x).2]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
