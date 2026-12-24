import Papers.WP.Proof.HigherOrder.V5ActualHandleInductionAtom

/-! Actual handle layer HasSum, genuine node count, and exact finite-deficit
identifications for the original coordinate-path contribution. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

def handleOperatorResidual (P : PsiTheory) (g t : ℕ) (d : List ℕ) (Y : ℝ) (L : ℕ) (z : ℝ) : ℝ :=
  recursiveHandle P g t d Y - truncationValue (nonseparatingSeries Y (formalHierarchyJet P Y) t d) L z

def handleCoordinatePathResidual (P : PsiTheory) (g : ℕ) (d : List ℕ) (Y : ℝ) (L : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
    handleOperatorResidual P g t ((beforeCoordinate d i t).eraseIdx i) Y L z

lemma handle_operator_residual_deficit_prefix
    (P : PsiTheory) (g t L : ℕ) (d : List ℕ) (hg : 2 ≤ g) (Y z : ℝ) :
    handleOperatorResidual P g t d Y L z =
      (∑ l ∈ Finset.range (deficit g (t :: d) + 1), weight Y l *
        (2 * (W P (g - 1) (d.length + 2) Y / W P g (d.length + 1) Y)) *
        (∑ u ∈ Finset.range (t + l - 1), profile P (g - 1) (contractionProfile t d l u) Y)) -
        truncationValue (nonseparatingSeries Y (formalHierarchyJet P Y) t d) L z := by
  unfold handleOperatorResidual
  rw [recursiveHandle_finite_prefix P g t d hg Y]

lemma handle_coordinate_residual_deficit_path
    (P : PsiTheory) (g L : ℕ) (d : List ℕ) (hg : 2 ≤ g) (Y z : ℝ) :
    handleCoordinatePathResidual P g d Y L z =
      ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
        let tail := (beforeCoordinate d i t).eraseIdx i
        (∑ l ∈ Finset.range (deficit g (t :: tail) + 1), weight Y l *
          (2 * (W P (g - 1) (tail.length + 2) Y / W P g (tail.length + 1) Y)) *
          (∑ u ∈ Finset.range (t + l - 1), profile P (g - 1) (contractionProfile t tail l u) Y)) -
          truncationValue (nonseparatingSeries Y (formalHierarchyJet P Y) t tail) L z := by
  unfold handleCoordinatePathResidual
  simp_rw [handle_operator_residual_deficit_prefix P g _ L _ hg Y z]

lemma actual_handle_kernel_node_residual_bound
    (P : PsiTheory) (g t L : ℕ) (d : List ℕ) (hg : 2 ≤ g)
    (Y z β F Cw : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) (hF : 0 ≤ F) (hCw : 0 ≤ Cw)
    (hwmom : Summable (fun l : ℕ => ((l : ℝ) + 1) * |weight Y l| * Real.exp (β * l)))
    (hwsum : (∑' l : ℕ, ((l : ℝ) + 1) * |weight Y l| * Real.exp (β * l)) ≤ Cw)
    (hatom : ∀ l u : ℕ, u < t + l - 1 →
      |handleAtomValue P g t d Y l u - truncationValue (handleAtomSeries P Y t d l u) L z| ≤
        F * Real.exp (β * ((t :: d).sum + l))) :
    |handleOperatorResidual P g t d Y L z| ≤
      Cw * F * (2 * ((t :: d).sum : ℝ) + (t :: d).length + 1) * Real.exp (β * (t :: d).sum) := by
  have hlayer (l : ℕ) : |handleLayerValue P g t d Y l - truncationValue (handleLayerSeries P Y t d l) L z| ≤
      F * (((t :: d).sum : ℝ) + 1) * ((l : ℝ) + 1) * Real.exp (β * ((t :: d).sum + l)) := by
    have hcount : ((t + l - 1 : ℕ) : ℝ) ≤ (((t :: d).sum : ℝ) + 1) * ((l : ℝ) + 1) := by
      have ht : ((t + l - 1 : ℕ) : ℝ) ≤ (t : ℝ) + l := by exact_mod_cast (Nat.sub_le (t + l) 1)
      have hm : (t : ℝ) ≤ ((t :: d).sum : ℝ) := by
        simp only [List.sum_cons, Nat.cast_add]
        exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      nlinarith [mul_nonneg (Nat.cast_nonneg (t :: d).sum : (0 : ℝ) ≤ (t :: d).sum) (Nat.cast_nonneg l), Nat.cast_nonneg (α := ℝ) l]
    rw [handleLayerValue, handleLayerSeries, truncationValue_finset_sum, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ u ∈ Finset.range (t + l - 1), F * Real.exp (β * ((t :: d).sum + l)) :=
        Finset.sum_le_sum (fun u hu => hatom l u (Finset.mem_range.mp hu))
      _ = ((t + l - 1 : ℕ) : ℝ) * (F * Real.exp (β * ((t :: d).sum + l))) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((((t :: d).sum : ℝ) + 1) * ((l : ℝ) + 1)) * (F * Real.exp (β * ((t :: d).sum + l))) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg hF (Real.exp_pos _).le)
      _ = _ := by ring
  let r : ℕ → ℝ := fun l => handleLayerValue P g t d Y l - truncationValue (handleLayerSeries P Y t d l) L z
  have hs := handle_layer_remainder_hasSum P g t L d hg Y z hY
  have hn : Summable (fun l : ℕ => |weight Y l * r l|) := by
    simpa only [r, Real.norm_eq_abs] using hs.summable.norm
  have hp (l : ℕ) : |weight Y l * r l| ≤
      (F * (((t :: d).sum : ℝ) + 1) * Real.exp (β * (t :: d).sum)) *
        (((l : ℝ) + 1) * |weight Y l| * Real.exp (β * l)) := by
    rw [abs_mul]
    have hb := mul_le_mul_of_nonneg_left (hlayer l) (abs_nonneg (weight Y l))
    apply hb.trans_eq
    rw [show β * (((t :: d).sum : ℝ) + l) = β * (t :: d).sum + β * l by ring, Real.exp_add]
    ring
  have hab := norm_tsum_le_tsum_norm hs.summable.norm
  rw [hs.tsum_eq] at hab
  simp only [Real.norm_eq_abs] at hab
  change |handleOperatorResidual P g t d Y L z| ≤ _ at hab
  apply hab.trans
  calc
    _ ≤ ∑' l : ℕ, (F * (((t :: d).sum : ℝ) + 1) * Real.exp (β * (t :: d).sum)) *
        (((l : ℝ) + 1) * |weight Y l| * Real.exp (β * l)) := hn.tsum_le_tsum hp (hwmom.mul_left _)
    _ = (F * (((t :: d).sum : ℝ) + 1) * Real.exp (β * (t :: d).sum)) *
        (∑' l : ℕ, ((l : ℝ) + 1) * |weight Y l| * Real.exp (β * l)) := tsum_mul_left
    _ ≤ (F * (((t :: d).sum : ℝ) + 1) * Real.exp (β * (t :: d).sum)) * Cw :=
      mul_le_mul_of_nonneg_left hwsum (by positivity)
    _ ≤ Cw * F * (2 * ((t :: d).sum : ℝ) + (t :: d).length + 1) * Real.exp (β * (t :: d).sum) := by
      have hc : ((t :: d).sum : ℝ) + 1 ≤ 2 * ((t :: d).sum : ℝ) + (t :: d).length + 1 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (t :: d).sum, Nat.cast_nonneg (α := ℝ) (t :: d).length]
      convert mul_le_mul_of_nonneg_left hc (show 0 ≤ Cw * F * Real.exp (β * (t :: d).sum) by positivity) using 1 <;> ring

#print axioms handle_operator_residual_deficit_prefix
#print axioms handle_coordinate_residual_deficit_path
#print axioms actual_handle_kernel_node_residual_bound
end WP.HigherOrder.V5
