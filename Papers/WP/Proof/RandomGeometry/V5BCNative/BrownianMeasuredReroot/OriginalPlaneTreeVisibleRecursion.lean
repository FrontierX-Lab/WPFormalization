import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisibleGreen

/-! Finite-depth recursions for the first two unnormalized moments. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility

def trunc (n : ℕ) (f : Forest → ℝ) : ℝ := ∑ t ∈ trees n, treeWeight t * f t

def massAt (n : ℕ) := trunc n fun _ => 1

def firstAt (H R : ℤ) (n : ℕ) (x : ℤ) := trunc n fun t => (visible H R t x : ℝ)

def secondAt (H R : ℤ) (n : ℕ) (x : ℤ) := trunc n fun t => (visible H R t x : ℝ) ^ 2

private def build (u : Fin 3 × Forest × Forest) : Forest := .node u.1 u.2.1 u.2.2

private theorem build_inj : Function.Injective build := by
  rintro ⟨i, l, r⟩ ⟨j, a, b⟩ h
  simpa [build] using h

private theorem trunc_step (n : ℕ) (f : Forest → ℝ) :
    trunc (n + 1) f = f .nil +
      (∑ i : Fin 3, trunc n (fun l => trunc n (fun r => f (.node i l r)))) / 12 := by
  have hn : (BinaryTree.nil : Forest) ∉ (Finset.univ ×ˢ trees n ×ˢ trees n).image build := by
    simp [build]
  have he : trees (n + 1) =
      insert BinaryTree.nil ((Finset.univ ×ˢ trees n ×ˢ trees n).image build) := rfl
  have hnil : treeWeight .nil = 1 := by simp [treeWeight]
  rw [trunc, he, Finset.sum_insert hn, Finset.sum_image build_inj.injOn, hnil, one_mul,
    Finset.sum_product, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_product]
  simp only [build, node_weight, trunc, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
  ring

private theorem trunc_add (n : ℕ) (f g : Forest → ℝ) :
    trunc n (fun t => f t + g t) = trunc n f + trunc n g := by
  simp only [trunc, mul_add, Finset.sum_add_distrib]

private theorem trunc_mul (n : ℕ) (a : ℝ) (f : Forest → ℝ) :
    trunc n (fun t => a * f t) = a * trunc n f := by
  simp only [trunc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem trunc_right (n : ℕ) (a : ℝ) (f : Forest → ℝ) :
    trunc n (fun t => f t * a) = trunc n f * a := by
  simp only [trunc, Finset.sum_mul, mul_assoc]

private theorem trunc_const (n : ℕ) (a : ℝ) : trunc n (fun _ => a) = massAt n * a := by
  simp only [trunc, massAt, mul_one, Finset.sum_mul]

private theorem first_node (n : ℕ) (f g : Forest → ℝ) :
    trunc n (fun l => trunc n (fun r => f l + g r)) =
      massAt n * trunc n f + massAt n * trunc n g := by
  simp only [trunc_add, trunc_const, trunc_mul]

private theorem second_node (n : ℕ) (f g : Forest → ℝ) :
    trunc n (fun l => trunc n (fun r => (f l + g r) ^ 2)) =
      massAt n * trunc n (fun l => f l ^ 2) + massAt n * trunc n (fun r => g r ^ 2) +
        2 * trunc n f * trunc n g := by
  simp only [add_sq, trunc_add, trunc_const, trunc_mul, trunc_right]
  ring

theorem first_step (H R : ℤ) (n : ℕ) {x : ℤ} (hx : 0 < x ∧ x < H) :
    firstAt H R (n + 1) x = source R x +
      (massAt n * (∑ i : Fin 3, firstAt H R n (offspring x i)) +
        3 * (massAt n * firstAt H R n x)) / 12 := by
  unfold firstAt
  rw [trunc_step]
  simp only [visible, hx.1, hx.2, and_self, true_and, ite_true, Nat.cast_add, first_node,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, source, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  norm_num
  exact mul_left_comm _ _ _

theorem second_step (H R : ℤ) (n : ℕ) {x : ℤ} (hx : 0 < x ∧ x < H) :
    secondAt H R (n + 1) x = source R x +
      (massAt n * (∑ i : Fin 3, secondAt H R n (offspring x i)) +
        3 * (massAt n * secondAt H R n x) +
        2 * (∑ i : Fin 3, firstAt H R n (offspring x i)) * firstAt H R n x) / 12 := by
  unfold firstAt secondAt
  rw [trunc_step]
  simp only [visible, hx.1, hx.2, and_self, true_and, ite_true, Nat.cast_add, second_node,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, source, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  split <;> norm_num <;> exact mul_left_comm _ _ _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility
