import Papers.WP.Proof.Local.MarkedSpatialAverage

/-! Positive semidefiniteness of the common-prefix covariance on
arbitrary finite address families, including repeated and empty paths. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

variable {J : Type} [Fintype J]

private def branch (p : List ℕ) := p.head?.getD 0

private def block (i : ℕ) (p : List ℕ) (x : ℝ) :=
  if p.head? = some i then x else 0

private theorem block_sum (s : Finset ℕ) (u v : List ℕ) (x y : ℝ) (h : branch u ∈ s) :
    x * y * ((shared u v : ℝ) * sigmaSq) =
      ∑ i ∈ s, block i u x * block i v y *
        (sigmaSq + (shared u.tail v.tail : ℝ) * sigmaSq) := by
  cases u with
  | nil => simp [shared,block]
  | cons a u =>
    rw [Finset.sum_eq_single_of_mem a h]
    · cases v with
      | nil => simp [shared,block]
      | cons b v =>
        by_cases hab : a = b
        · subst b
          simp [shared,block]
          ring_nf
          simp
        · simp [shared,block,hab,Ne.symm hab]
    · intro j _ hj
      simp [block,Ne.symm hj]

private theorem constant_part (b : J → ℝ) (C : J → J → ℝ) :
    (∑ j, ∑ k, b j * b k * (sigmaSq + C j k)) =
      (∑ j, b j)^2 * sigmaSq + quadratic b C := by
  simp only [mul_add,Finset.sum_add_distrib,quadratic]
  rw [pow_two,Finset.sum_mul,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum,Finset.sum_mul]

theorem sharedKernel_nonneg (b : J → ℝ) (p : J → List ℕ) :
    0 ≤ quadratic b (sharedKernel p) := by
  suffices ∀ d : ℕ, (∀ j, (p j).length ≤ d) → 0 ≤ quadratic b (sharedKernel p) by
    exact this (Finset.univ.sup fun j => (p j).length) fun j =>
      Finset.le_sup (f := fun j => (p j).length) (Finset.mem_univ j)
  intro d
  induction d generalizing p b with
  | zero =>
    intro hp
    have h (j : J) : p j = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hp j))
    simp [quadratic,sharedKernel,h,shared]
  | succ d ih =>
    intro hp
    let S := Finset.univ.image fun j => branch (p j)
    have hs (j : J) : branch (p j) ∈ S :=
      Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩
    let c (i : ℕ) (j : J) := block i (p j) (b j)
    let q (j : J) := (p j).tail
    have hq (j : J) : (q j).length ≤ d := by
      dsimp only [q]
      rw [List.length_tail]
      have := hp j
      omega
    have he : quadratic b (sharedKernel p) =
        ∑ i ∈ S, ((∑ j, c i j)^2 * sigmaSq + quadratic (c i) (sharedKernel q)) := by
      unfold quadratic sharedKernel
      simp_rw [fun j k => block_sum S (p j) (p k) (b j) (b k) (hs j)]
      conv_lhs =>
        arg 2
        ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => constant_part (c i) (sharedKernel q)
    rw [he]
    exact Finset.sum_nonneg fun i _ =>
      add_nonneg (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) (ih (c i) q hq)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
