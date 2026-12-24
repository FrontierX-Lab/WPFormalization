import Papers.WP.Proof.AlgebraicGeometry.ActualPencilInfinitesimalBaseCalculation

/-! Weighted polynomial bounds for pencil tables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {K ι : Type} [Field K]

/-- A bound on the degree of the polynomial after adding an output weight.
If the weight is too large the polynomial has to be zero. -/
def Bound (a b : ℕ) (p : K[X]) : Prop := p ≠ 0 → p.natDegree + b ≤ a

/-- Leading entry in the shifted degree, allowing negative degrees. -/
def topCoeff (a b : ℕ) (p : K[X]) : K := if b ≤ a then p.coeff (a - b) else 0

namespace Bound

variable {a b c d i j : ℕ} {p q : K[X]}

theorem zero (a b : ℕ) : Bound a b (0 : K[X]) := fun h => (h rfl).elim

theorem weaken (h : Bound a b p) (he : a + j ≤ b + i) : Bound i j p := by
  intro hp
  have := h hp
  omega

theorem add (hp : Bound a b p) (hq : Bound a b q) : Bound a b (p + q) := by
  by_cases h : p = 0
  · simpa [h] using hq
  by_cases g : q = 0
  · simpa [g] using hp
  intro _
  have := hp h
  have := hq g
  have := natDegree_add_le p q
  omega

theorem sub (hp : Bound a b p) (hq : Bound a b q) : Bound a b (p - q) := by
  rw [sub_eq_add_neg]
  apply hp.add
  intro h
  rw [natDegree_neg]
  exact hq (neg_ne_zero.mp h)

theorem smul (hp : Bound a b p) (x : K) : Bound a b (x • p) := by
  intro h
  have hn : p ≠ 0 := fun e => h (by rw [e, smul_zero])
  exact (Nat.add_le_add_right (natDegree_smul_le x p) _).trans (hp hn)

theorem mul (hp : Bound a b p) (hq : Bound c d q) (he : a + c + j ≤ b + d + i) :
    Bound i j (p * q) := by
  intro h
  have hx := left_ne_zero_of_mul h
  have hy := right_ne_zero_of_mul h
  rw [natDegree_mul hx hy]
  have := hp hx
  have := hq hy
  omega

theorem sum [Fintype ι] {f : ι → K[X]} (h : ∀ x, Bound a b (f x)) :
    Bound a b (∑ x, f x) := by
  classical
  exact Finset.sum_induction _ (Bound a b) (fun _ _ => add) (zero _ _) (fun i _ => h i)

theorem mem_iff : Bound a b p ↔ p ∈ degreeLT K (a + 1 - b) := by
  by_cases h : p = 0
  · rw [h]
    exact iff_of_true (zero _ _) (Submodule.zero_mem _)
  rw [mem_degreeLT, degree_eq_natDegree h, Nat.cast_lt]
  exact ⟨fun hh => by have := hh h; omega, fun hh _ => by omega⟩

theorem top_eq (hp : Bound a b p) (h : p ≠ 0) :
    topCoeff a b p = if p.natDegree + b = a then p.leadingCoeff else 0 := by
  have := hp h
  rw [topCoeff, ite_eq_left (by omega)]
  split_ifs with he
  · rw [show a - b = p.natDegree by omega, coeff_natDegree]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem top_mul (hp : Bound a b p) (hq : Bound c d q) (he : a + c + j = b + d + i) :
    topCoeff i j (p * q) = topCoeff a b p * topCoeff c d q := by
  by_cases h : p = 0
  · simp [h, topCoeff]
  by_cases g : q = 0
  · simp [g, topCoeff]
  rw [(hp.mul hq he.le).top_eq (mul_ne_zero h g), hp.top_eq h, hq.top_eq g,
    natDegree_mul h g, leadingCoeff_mul]
  have := hp h
  have := hq g
  split_ifs <;> first | omega | simp

theorem top_sum [Fintype ι] (a b : ℕ) (f : ι → K[X]) :
    topCoeff a b (∑ i, f i) = ∑ i, topCoeff a b (f i) := by
  by_cases h : b ≤ a <;> simp [topCoeff, h, finsetSum_coeff]

theorem top_zero (hp : Bound a b p) (h : a < i) : topCoeff i b p = 0 := by
  by_cases g : p = 0
  · simp [topCoeff, g]
  have := hp g
  rw [(hp.weaken (show a + b ≤ b + i by omega)).top_eq g, ite_eq_right (by omega)]

theorem lower (hp : Bound a b p) (h : topCoeff a b p = 0) : Bound (a - 1) b p := by
  intro g
  rw [hp.top_eq g] at h
  split_ifs at h with he
  · exact (leadingCoeff_ne_zero.mpr g h).elim
  have := hp g
  omega

end Bound

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
