import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTiltBarrier

/-! Exact finite-depth sums on the labelled plane forests used by the
pointed quadrangulation encoding. No passage to formal power series. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

abbrev Forest := BinaryTree (Fin 3)

def mass (w : ℤ → ℝ) : Forest → ℤ → ℝ
  | .nil, x => w x
  | .node m l r, x => mass w l (offspring x m) * mass w r x / 12

theorem mass_bounds (R : ℕ) (t : Forest) (x : ℤ) :
    0 ≤ mass atom t x ∧ mass atom t x ≤ mass (tilt R) t x := by
  induction t generalizing x with
  | nil =>
    simp only [mass, atom, tilt]
    split
    · split <;> simp [weight_ge]
    · simp
  | node m l r hl hr =>
    obtain ⟨hl₀, hl₁⟩ := hl (offspring x m)
    obtain ⟨hr₀, hr₁⟩ := hr x
    rw [mass, mass]
    exact ⟨by positivity, div_le_div_of_nonneg_right
      (mul_le_mul hl₁ hr₁ hr₀ (hl₀.trans hl₁)) (by norm_num)⟩

private def join (u : Fin 3 × Forest × Forest) : Forest := .node u.1 u.2.1 u.2.2

private theorem join_inj : Function.Injective join := by
  rintro ⟨i, l, r⟩ ⟨j, a, b⟩ h
  simpa [join] using h

def trees : ℕ → Finset Forest
  | 0 => ∅
  | n + 1 => insert .nil ((Finset.univ ×ˢ trees n ×ˢ trees n).image join)

theorem mem_trees {t : Forest} {n : ℕ} (ht : t.numNodes < n) : t ∈ trees n := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    rw [trees]
    cases t with
    | nil => exact Finset.mem_insert_self _ _
    | node m l r =>
      simp only [BinaryTree.numNodes] at ht
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(m, l, r), ?_, rfl⟩)
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
        ⟨ih (show l.numNodes < n by omega), ih (show r.numNodes < n by omega)⟩⟩

def total (w : ℤ → ℝ) (n : ℕ) (x : ℤ) : ℝ := ∑ t ∈ trees n, mass w t x

theorem total_recursion (w : ℤ → ℝ) (n : ℕ) (x : ℤ) :
    total w (n + 1) x = w x +
      (∑ m : Fin 3, total w n (offspring x m)) * total w n x / 12 := by
  have hn : (BinaryTree.nil : Forest) ∉ (Finset.univ ×ˢ trees n ×ˢ trees n).image join := by
    simp [join]
  rw [total, trees, Finset.sum_insert hn, Finset.sum_image join_inj.injOn, mass,
    Finset.sum_product, Finset.sum_mul, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_product]
  simp only [join, mass, total, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_comm

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
