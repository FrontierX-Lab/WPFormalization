import Papers.WP.Proof.HigherOrder.V5SelectedActualMergerInputs
import Papers.WP.Proof.HigherOrder.RecursiveMerger

/-! True weighted HasSum and finite-label algebra for the actual merger
residual. The final producer supplies the pointwise hypothesis by the actual
lower-order atom, rather than assuming a completed row. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

def mergerOperatorResidual (P : PsiTheory) (g t : ℕ) (d : List ℕ) (Y : ℝ) (L : ℕ) (z : ℝ) : ℝ :=
  recursiveMerger P g t d Y -
    truncationValue (mergerSeries Y (formalHierarchyJet P Y) t d) L z

def mergerCoordinatePathResidual (P : PsiTheory) (g : ℕ) (d : List ℕ) (Y : ℝ) (L : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
    mergerOperatorResidual P g t ((beforeCoordinate d i t).eraseIdx i) Y L z

/-- The infinite actual kernel representation is exactly the source deficit prefix. -/
lemma merger_operator_residual_deficit_prefix
    (P : PsiTheory) (g t L : ℕ) (d : List ℕ) (hg : 2 ≤ g) (Y z : ℝ) :
    mergerOperatorResidual P g t d Y L z =
      (∑ l ∈ Finset.range (deficit g (t :: d) + 1), weight Y l *
        (W P g d.length Y / W P g (d.length + 1) Y) *
        (∑ j ∈ Finset.range d.length, (2 * (d[j]! : ℝ) + 1) *
          (if 1 ≤ t + d[j]! + l then profile P g (mergerProfile t d l j) Y else 0))) -
        truncationValue (mergerSeries Y (formalHierarchyJet P Y) t d) L z := by
  unfold mergerOperatorResidual
  rw [recursiveMerger_finite_prefix P g t d hg Y]

lemma merger_coordinate_residual_deficit_path
    (P : PsiTheory) (g L : ℕ) (d : List ℕ) (hg : 2 ≤ g) (Y z : ℝ) :
    mergerCoordinatePathResidual P g d Y L z =
      ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
        let tail := (beforeCoordinate d i t).eraseIdx i
        (∑ l ∈ Finset.range (deficit g (t :: tail) + 1), weight Y l *
          (W P g tail.length Y / W P g (tail.length + 1) Y) *
          (∑ j ∈ Finset.range tail.length, (2 * (tail[j]! : ℝ) + 1) *
            (if 1 ≤ t + tail[j]! + l then profile P g (mergerProfile t tail l j) Y else 0))) -
          truncationValue (mergerSeries Y (formalHierarchyJet P Y) t tail) L z := by
  unfold mergerCoordinatePathResidual
  simp_rw [merger_operator_residual_deficit_prefix P g _ L _ hg Y z]

lemma actual_merger_kernel_label_residual_bound
    (P : PsiTheory) (g t L : ℕ) (d : List ℕ) (hg : 2 ≤ g)
    (Y z β F Cw : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) (hF : 0 ≤ F) (hCw : 0 ≤ Cw)
    (hwmom : Summable (fun l : ℕ => |weight Y l| * Real.exp (β * l)))
    (hwsum : (∑' l : ℕ, |weight Y l| * Real.exp (β * l)) ≤ Cw)
    (hatom : ∀ j : ℕ, j < d.length → ∀ l : ℕ,
      |mergerAtomValue P g t d Y j l - truncationValue (mergerAtomSeries P Y t d j l) L z| ≤
        F * Real.exp (β * ((t :: d).sum + l))) :
    |mergerOperatorResidual P g t d Y L z| ≤
      Cw * F * (2 * ((t :: d).sum : ℝ) + (t :: d).length + 1) * Real.exp (β * (t :: d).sum) := by
  have hjbound (j : ℕ) (hj : j < d.length) :
      |(∑' l : ℕ, weight Y l * mergerAtomValue P g t d Y j l) -
        truncationValue (coefficientSum (fun l => PowerSeries.C (weight Y l) * mergerAtomSeries P Y t d j l)) L z| ≤
        Cw * F * Real.exp (β * (t :: d).sum) := by
    let r : ℕ → ℝ := fun l => mergerAtomValue P g t d Y j l - truncationValue (mergerAtomSeries P Y t d j l) L z
    have hs := merger_atom_remainder_hasSum P g t j L d hg hj Y z hY
    have hn : Summable (fun l : ℕ => |weight Y l * r l|) := by
      simpa only [r, Real.norm_eq_abs] using hs.summable.norm
    have hp (l : ℕ) : |weight Y l * r l| ≤
        (F * Real.exp (β * (t :: d).sum)) * (|weight Y l| * Real.exp (β * l)) := by
      rw [abs_mul]
      have hb := mul_le_mul_of_nonneg_left (hatom j hj l) (abs_nonneg (weight Y l))
      apply hb.trans_eq
      rw [mul_add, Real.exp_add]
      ring
    have hab := norm_tsum_le_tsum_norm hs.summable.norm
    rw [hs.tsum_eq] at hab
    simp only [Real.norm_eq_abs] at hab
    apply hab.trans
    calc
      _ ≤ ∑' l : ℕ, (F * Real.exp (β * (t :: d).sum)) * (|weight Y l| * Real.exp (β * l)) :=
        hn.tsum_le_tsum hp (hwmom.mul_left _)
      _ = (F * Real.exp (β * (t :: d).sum)) * (∑' l : ℕ, |weight Y l| * Real.exp (β * l)) := tsum_mul_left
      _ ≤ (F * Real.exp (β * (t :: d).sum)) * Cw := mul_le_mul_of_nonneg_left hwsum (by positivity)
      _ = _ := by ring
  have hcount : (∑ j ∈ Finset.range d.length, (2 * (d[j]! : ℝ) + 1)) ≤
      2 * ((t :: d).sum : ℝ) + (t :: d).length + 1 := by
    have hs := sum_range_getElem d (fun k : ℕ => (k : ℝ))
    have hc : (d.map (fun k : ℕ => (k : ℝ))).sum = (d.sum : ℝ) :=
      (map_list_sum (Nat.castAddMonoidHom ℝ) d).symm
    rw [hc] at hs
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) t]
  rw [mergerOperatorResidual, recursiveMerger_remainder_identity P g t L d Y z hY]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range d.length, (2 * (d[j]! : ℝ) + 1) *
        (Cw * F * Real.exp (β * (t :: d).sum)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (d[j]! : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left (hjbound j (Finset.mem_range.mp hj)) (by positivity)
    _ = (∑ j ∈ Finset.range d.length, (2 * (d[j]! : ℝ) + 1)) *
        (Cw * F * Real.exp (β * (t :: d).sum)) := by rw [Finset.sum_mul]
    _ ≤ (2 * ((t :: d).sum : ℝ) + (t :: d).length + 1) *
        (Cw * F * Real.exp (β * (t :: d).sum)) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by ring

lemma merger_prescribed_path_exponential_sum
    (M a σ₁ : ℝ) (p L : ℕ) (d : List ℕ) (hd : d.length = p)
    (hM : 2 ≤ M) (ha : 0 < a) (hσ₁ : 0 < σ₁) (hp : 1 ≤ p) (hL : 2 ≤ L) :
    (∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
      (2 * ((beforeCoordinate d i t).sum : ℝ) + p + 1) *
        Real.exp ((σ₁ + a * (L - 1 : ℕ) / L) * (beforeCoordinate d i t).sum)) ≤
      (6 / (Real.exp σ₁ - 1)) * exponentialOrderScale M a p L * Real.exp ((σ₁ + a) * d.sum) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hβ : σ₁ ≤ σ₁ + a * (L - 1 : ℕ) / L := by
    have hx : 0 ≤ a * (L - 1 : ℕ) / L := by positivity
    linarith
  have hpath := coordinate_path_linear_exponential_sum_bound hσ₁ hβ d
  rw [hd] at hpath
  have hgap := normalized_linear_path_gap (j := L) (k := L - 1) (D := d.sum) ha hM hp (by omega)
  have hden : 0 < Real.exp σ₁ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hσ₁)
  have heq : Real.exp ((σ₁ + a * (L - 1 : ℕ) / L) * d.sum) =
      Real.exp (-(a * ((L : ℝ) - (L - 1 : ℕ)) / L) * d.sum) * Real.exp ((σ₁ + a) * d.sum) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [heq] at hpath
  rw [hd]
  apply hpath.trans
  have hb := mul_le_mul_of_nonneg_right hgap (Real.exp_pos ((σ₁ + a) * d.sum)).le
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 / (Real.exp σ₁ - 1) by positivity)
  convert hb' using 1 <;> ring

#print axioms merger_operator_residual_deficit_prefix
#print axioms merger_coordinate_residual_deficit_path
#print axioms actual_merger_kernel_label_residual_bound
#print axioms merger_prescribed_path_exponential_sum
end WP.HigherOrder.V5
