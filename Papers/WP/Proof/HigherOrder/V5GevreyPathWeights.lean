import Papers.WP.Proof.HigherOrder.FixedPathRemainder
import Mathlib.Analysis.SpecialFunctions.Exp
import Papers.WP.Proof.Analysis.FiniteExpGevrey
import Papers.WP.Proof.HigherOrder.ComplexTriangular

set_option autoImplicit false

/-! V5 C1: the actual coordinate path and the exponent gap that saves one order factorial. -/
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter
open scoped Topology

/-- The old prescribed coordinate path visits every total degree exactly once. -/
lemma coordinate_path_sum_by_degree (d : List ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
      f (beforeCoordinate d i t).sum) = ∑ m ∈ Finset.range d.sum, f m := by
  let F : List ℕ → ℝ := fun v => ∑ m ∈ Finset.range v.sum, f m
  have hstep (i : ℕ) (hi : i < d.length) (t : ℕ) :
      F (beforeCoordinate d i (t + 1)) - F (beforeCoordinate d i t) =
        f (beforeCoordinate d i t).sum := by
    have hs := raiseDegree_sum (beforeCoordinate d i t) i
      (by simpa only [beforeCoordinate_length] using hi)
    rw [raiseDegree_beforeCoordinate d i t hi] at hs
    dsimp only [F]
    rw [hs, Finset.sum_range_succ]
    ring
  have hpath := fixed_coordinate_path_telescope F d
  calc
    _ = ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
        (F (beforeCoordinate d i (t + 1)) - F (beforeCoordinate d i t)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro t _ht
      exact (hstep i (Finset.mem_range.mp hi) t).symm
    _ = F d - F (List.replicate d.length 0) := hpath.symm
    _ = _ := by simp [F]

def exponentialOrderScale (M a : ℝ) (p j : ℕ) : ℝ := (p : ℝ) + M * j / a

lemma exponentialOrderScale_pos {M a : ℝ} {p j : ℕ}
    (hM : 0 < M) (ha : 0 < a) (hj : 1 ≤ j) :
    0 < exponentialOrderScale M a p j := by
  unfold exponentialOrderScale
  have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  positivity

lemma child_exponent_scale_identity {M a : ℝ} {j k p : ℕ}
    (ha : 0 < a) (hk : 1 ≤ k) (hkj : k < j) :
    exponentialOrderScale M (a * k / j) p k = exponentialOrderScale M a p j := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  unfold exponentialOrderScale
  field_simp [ha.ne', hk0, hj0]

lemma linear_degree_exponential_gap {α D p : ℝ} (hα : 0 < α) (hD : 0 ≤ D) (hp : 0 ≤ p) :
    (D + p + 1) * Real.exp (-α * D) ≤ p + 1 + Real.exp (-1) / α := by
  have hpeak := Real.mul_exp_neg_le_exp_neg_one (α * D)
  rw [show -(α * D) = -α * D by ring] at hpeak
  have hexp : Real.exp (-α * D) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hterm : D * Real.exp (-α * D) ≤ Real.exp (-1) / α := by
    apply (le_div_iff₀ hα).mpr
    nlinarith only [hpeak]
  have hscalar := mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ p + 1)
  nlinarith

lemma normalized_linear_path_gap {M a : ℝ} {p j k D : ℕ}
    (ha : 0 < a) (hM : 2 ≤ M) (hp : 1 ≤ p) (hk : k < j) :
    ((D : ℝ) + p + 1) * Real.exp (-(a * (j - k) / j) * D) ≤
      3 * exponentialOrderScale M a p j := by
  have hj : 1 ≤ j := by omega
  have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hr : (1 : ℝ) ≤ (j - k : ℕ) := by exact_mod_cast (show 1 ≤ j - k by omega)
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hα : 0 < a * (j - k : ℕ) / j := div_pos (mul_pos ha (by linarith)) hjR
  have hgap := linear_degree_exponential_gap hα (Nat.cast_nonneg D) (Nat.cast_nonneg p)
  have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hi : Real.exp (-1) / (a * (j - k : ℕ) / j) ≤ (j : ℝ) / a := by
    apply (div_le_iff₀ hα).mpr
    have hc : (j : ℝ) / a * (a * (j - k : ℕ) / j) = (j - k : ℕ) := by
      field_simp
    rw [hc]
    exact he.trans hr
  have hs : (p : ℝ) + 1 + (j : ℝ) / a ≤ 3 * exponentialOrderScale M a p j := by
    unfold exponentialOrderScale
    rw [mul_div_assoc]
    have hjpos : 0 ≤ (j : ℝ) / a := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hM hjpos]
  simpa only [Nat.cast_sub (Nat.le_of_lt hk)] using
    hgap.trans ((add_le_add (le_refl ((p : ℝ) + 1)) hi).trans hs)

lemma finite_exponential_sum_bound {σ₀ σ : ℝ} (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (D : ℕ) :
    (∑ m ∈ Finset.range D, Real.exp (σ * m)) ≤
      Real.exp (σ * D) / (Real.exp σ₀ - 1) := by
  have hden : 0 < Real.exp σ₀ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hσ₀)
  have hfun (m : ℕ) : (Real.exp σ) ^ m = Real.exp (σ * m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hg := geom_sum_mul (Real.exp σ) D
  simp_rw [hfun] at hg
  apply (le_div_iff₀ hden).mpr
  calc
    _ ≤ (∑ m ∈ Finset.range D, Real.exp (σ * m)) * (Real.exp σ - 1) := by
      apply mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Real.exp_le_exp.mpr hσ) 1)
      exact Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
    _ = Real.exp (σ * D) - 1 := hg
    _ ≤ _ := by linarith

lemma linear_geometric_path_sum_bound {σ₀ σ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (D p : ℕ) :
    (∑ m ∈ Finset.range D, (2 * (m : ℝ) + p + 1) * Real.exp (σ * m)) ≤
      2 * ((D : ℝ) + p + 1) / (Real.exp σ₀ - 1) * Real.exp (σ * D) := by
  have hcount {m : ℕ} (hm : m ∈ Finset.range D) :
      2 * (m : ℝ) + p + 1 ≤ 2 * ((D : ℝ) + p + 1) := by
    have hmR : (m : ℝ) ≤ D := by exact_mod_cast (Finset.mem_range.mp hm).le
    linarith [show (0 : ℝ) ≤ p from Nat.cast_nonneg p]
  calc
    _ ≤ ∑ m ∈ Finset.range D, 2 * ((D : ℝ) + p + 1) * Real.exp (σ * m) := by
      exact Finset.sum_le_sum (fun m hm =>
        mul_le_mul_of_nonneg_right (hcount hm) (Real.exp_pos _).le)
    _ = 2 * ((D : ℝ) + p + 1) * ∑ m ∈ Finset.range D, Real.exp (σ * m) := by
      rw [Finset.mul_sum]
    _ ≤ 2 * ((D : ℝ) + p + 1) * (Real.exp (σ * D) / (Real.exp σ₀ - 1)) :=
      mul_le_mul_of_nonneg_left (finite_exponential_sum_bound hσ₀ hσ D) (by positivity)
    _ = _ := by ring

/-- V5 path-sum on the original prescribed coordinate path, with no loss of a factor D. -/
lemma coordinate_path_linear_exponential_sum_bound {σ₀ σ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (d : List ℕ) :
    (∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
      (2 * ((beforeCoordinate d i t).sum : ℝ) + d.length + 1) *
        Real.exp (σ * (beforeCoordinate d i t).sum)) ≤
      2 * ((d.sum : ℝ) + d.length + 1) / (Real.exp σ₀ - 1) * Real.exp (σ * d.sum) := by
  rw [coordinate_path_sum_by_degree d
    (fun m => (2 * (m : ℝ) + d.length + 1) * Real.exp (σ * m))]
  exact linear_geometric_path_sum_bound hσ₀ hσ d.sum d.length

lemma profileAtOrder_exponential_path_bound (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ)
    (F : ComplexCanonical.HierarchyJet) (j : ℕ) (d : List ℕ)
    {C σ₀ σ : ℝ} (hC : 0 ≤ C) (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ)
    (hinc : ∀ i ∈ Finset.range d.length, ∀ t ∈ Finset.range d[i]!,
      ‖ComplexCanonical.adjacentCoefficient P R z F j i (beforeCoordinate d i t)‖ ≤
        C * (2 * ((beforeCoordinate d i t).sum : ℝ) + d.length + 1) *
          Real.exp (σ * (beforeCoordinate d i t).sum)) :
    ‖ComplexCanonical.profileAtOrder P R z F j d‖ ≤
      C * (2 * ((d.sum : ℝ) + d.length + 1) / (Real.exp σ₀ - 1) *
        Real.exp (σ * d.sum)) := by
  unfold ComplexCanonical.profileAtOrder
  calc
    _ ≤ ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
        ‖ComplexCanonical.adjacentCoefficient P R z F j i (beforeCoordinate d i t)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
        C * (2 * ((beforeCoordinate d i t).sum : ℝ) + d.length + 1) *
          Real.exp (σ * (beforeCoordinate d i t).sum) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun t ht => hinc i hi t ht))
    _ = C * (∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
        (2 * ((beforeCoordinate d i t).sum : ℝ) + d.length + 1) *
          Real.exp (σ * (beforeCoordinate d i t).sum)) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (coordinate_path_linear_exponential_sum_bound hσ₀ hσ d) hC

lemma fixed_marking_order_scale_factorial {p : ℕ} {M : ℝ} (hM : 0 ≤ M) (j : ℕ) :
    ((p : ℝ) + M * j) ^ j ≤ (((p : ℝ) + M) * Real.exp 1) ^ j * (j.factorial : ℝ) := by
  by_cases hj : j = 0
  · subst j; simp
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hbase : (p : ℝ) + M * j ≤ ((p : ℝ) + M) * j := by
    nlinarith [mul_le_mul_of_nonneg_left hj1 (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  calc
    _ ≤ (((p : ℝ) + M) * j) ^ j := pow_le_pow_left₀ (by positivity) hbase _
    _ = ((p : ℝ) + M) ^ j * (j : ℝ) ^ j := mul_pow _ _ _
    _ ≤ ((p : ℝ) + M) ^ j * (Real.exp 1 ^ j * (j.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (WP.Analysis.order_pow_le_exp_factorial j) (by positivity)
    _ = _ := by rw [mul_pow]; ring

lemma profileAtOrder_split_exponential_path_bound (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ)
    (F : ComplexCanonical.HierarchyJet) (N : ℕ) (d : List ℕ)
    (AL AS σ₀ σL σ : ℝ) (hAL : 0 ≤ AL) (hAS : 0 ≤ AS)
    (hσ₀ : 0 < σ₀) (hσL : σ₀ ≤ σL) (hσ : σ₀ ≤ σ)
    (hlinear : ∀ i ∈ Finset.range d.length, ∀ t ∈ Finset.range d[i]!,
      let v := beforeCoordinate d i t
      ‖PowerSeries.coeff N (ComplexCanonical.mergerSeries R z F v[i]! (v.eraseIdx i) +
        ComplexCanonical.nonseparatingSeries R z F v[i]! (v.eraseIdx i))‖ ≤
        AL * (2 * (v.sum : ℝ) + d.length + 1) * Real.exp (σL * v.sum))
    (hseparating : ∀ i ∈ Finset.range d.length, ∀ t ∈ Finset.range d[i]!,
      let v := beforeCoordinate d i t
      ‖PowerSeries.coeff N (ComplexCanonical.separatingSeries P R z F N v[i]! (v.eraseIdx i))‖ ≤
        AS * Real.exp (σ * v.sum)) :
    ‖ComplexCanonical.profileAtOrder P R z F N d‖ ≤
      AL * (2 * ((d.sum : ℝ) + d.length + 1) / (Real.exp σ₀ - 1) * Real.exp (σL * d.sum)) +
        AS * (Real.exp (σ * d.sum) / (Real.exp σ₀ - 1)) := by
  have hpoint (i : ℕ) (hi : i ∈ Finset.range d.length) (t : ℕ) (ht : t ∈ Finset.range d[i]!) :
      ‖ComplexCanonical.adjacentCoefficient P R z F N i (beforeCoordinate d i t)‖ ≤
        AL * (2 * ((beforeCoordinate d i t).sum : ℝ) + d.length + 1) * Real.exp (σL * (beforeCoordinate d i t).sum) +
          AS * Real.exp (σ * (beforeCoordinate d i t).sum) := by
    unfold ComplexCanonical.adjacentCoefficient
    rw [norm_neg, map_add]
    exact (norm_add_le _ _).trans (add_le_add (hlinear i hi t ht) (hseparating i hi t ht))
  have hpure : (∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
      Real.exp (σ * (beforeCoordinate d i t).sum)) ≤ Real.exp (σ * d.sum) / (Real.exp σ₀ - 1) := by
    rw [coordinate_path_sum_by_degree d (fun m => Real.exp (σ * m))]
    exact finite_exponential_sum_bound hσ₀ hσ d.sum
  unfold ComplexCanonical.profileAtOrder
  calc
    _ ≤ ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
        ‖ComplexCanonical.adjacentCoefficient P R z F N i (beforeCoordinate d i t)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
        (AL * (2 * ((beforeCoordinate d i t).sum : ℝ) + d.length + 1) * Real.exp (σL * (beforeCoordinate d i t).sum) +
          AS * Real.exp (σ * (beforeCoordinate d i t).sum)) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun t ht => hpoint i hi t ht))
    _ = AL * (∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
        (2 * ((beforeCoordinate d i t).sum : ℝ) + d.length + 1) * Real.exp (σL * (beforeCoordinate d i t).sum)) +
          AS * (∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!, Real.exp (σ * (beforeCoordinate d i t).sum)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      (coordinate_path_linear_exponential_sum_bound hσ₀ hσL d) hAL) (mul_le_mul_of_nonneg_left hpure hAS)

/-- The actual old profile path spends only the one available parent order weight. -/
lemma profileAtOrder_single_weight_path_bound (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ)
    (F : ComplexCanonical.HierarchyJet) (j k : ℕ) (d : List ℕ)
    {C M a σ₀ : ℝ} (hC : 0 ≤ C) (hM : 2 ≤ M) (ha : 0 < a) (hσ₀ : 0 < σ₀)
    (hd : 1 ≤ d.length) (hk : k < j)
    (hinc : ∀ i ∈ Finset.range d.length, ∀ t ∈ Finset.range d[i]!,
      ‖ComplexCanonical.adjacentCoefficient P R z F j i (beforeCoordinate d i t)‖ ≤
        C * exponentialOrderScale M a d.length j ^ (j - 1) *
          (2 * ((beforeCoordinate d i t).sum : ℝ) + d.length + 1) *
            Real.exp ((σ₀ + a * k / j) * (beforeCoordinate d i t).sum)) :
    ‖ComplexCanonical.profileAtOrder P R z F j d‖ ≤
      (6 * C / (Real.exp σ₀ - 1)) * exponentialOrderScale M a d.length j ^ j *
        Real.exp ((σ₀ + a) * d.sum) := by
  let Z := exponentialOrderScale M a d.length j
  have hj : 1 ≤ j := by omega
  have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hZ : 0 < Z := exponentialOrderScale_pos (by linarith) ha hj
  have hden : 0 < Real.exp σ₀ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hσ₀)
  have hσ : σ₀ ≤ σ₀ + a * k / j := le_add_of_nonneg_right (by positivity)
  have hb := profileAtOrder_exponential_path_bound P R z F j d
    (mul_nonneg hC (pow_nonneg hZ.le _)) hσ₀ hσ hinc
  have hg := normalized_linear_path_gap (D := d.sum) ha hM hd hk
  have he : Real.exp ((σ₀ + a * k / j) * d.sum) =
      Real.exp ((σ₀ + a) * d.sum) * Real.exp (-(a * (j - k) / j) * d.sum) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hpow : Z ^ j = Z ^ (j - 1) * Z :=
    (congrArg (fun n : ℕ => Z ^ n) (Nat.sub_add_cancel hj)).symm.trans (pow_succ Z (j - 1))
  calc
    _ ≤ (C * Z ^ (j - 1)) *
        (2 * ((d.sum : ℝ) + d.length + 1) / (Real.exp σ₀ - 1) *
          Real.exp ((σ₀ + a * k / j) * d.sum)) := hb
    _ = (2 * C / (Real.exp σ₀ - 1) * Z ^ (j - 1) * Real.exp ((σ₀ + a) * d.sum)) *
        (((d.sum : ℝ) + d.length + 1) * Real.exp (-(a * (j - k) / j) * d.sum)) := by
      rw [he]
      ring
    _ ≤ (2 * C / (Real.exp σ₀ - 1) * Z ^ (j - 1) * Real.exp ((σ₀ + a) * d.sum)) * (3 * Z) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by change _ = (6 * C / (Real.exp σ₀ - 1)) * Z ^ j * _; rw [hpow]; ring

#print axioms coordinate_path_sum_by_degree
#print axioms child_exponent_scale_identity
#print axioms normalized_linear_path_gap
#print axioms coordinate_path_linear_exponential_sum_bound
#print axioms profileAtOrder_exponential_path_bound
#print axioms fixed_marking_order_scale_factorial
#print axioms profileAtOrder_split_exponential_path_bound
#print axioms profileAtOrder_single_weight_path_bound

end WP.HigherOrder.V5
