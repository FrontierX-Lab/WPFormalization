import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRecursions
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealGeometricPsiSymmetry
import Papers.WP.Proof.Intersection.KdV.GenusKdV.OriginalKdV

/-! Only positive genus components contribute to the two auxiliary markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Analysis.DifferentialPolynomials

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Descendant

variable (P : WP.PsiTheory)
def cut (ψ : ℕ → List ℤ → ℝ) (g : ℕ) (L : List ℤ) (j : ℕ) :=
  ∑ I ∈ (Finset.range L.length).powerset,
    ψ j (List.replicate 2 0 ++ WP.selected L I) *
      ψ (g - j) (List.replicate 2 0 ++ WP.selected L ((Finset.range L.length) \ I))

def boundary (ψ : ℕ → List ℤ → ℝ) (g : ℕ) (L : List ℤ) :=
  ψ (g - 1) (List.replicate 4 0 ++ L) / 12 +
    (1 / 2 : ℝ) * ∑ j ∈ Finset.Ioo 0 g, cut ψ g L j

/-- The only samples needed have one distinguished largest exponent and no small exponents. -/
def PrimitiveBoundary : Prop :=
  ∀ (g : ℕ) (m : ℤ) (d : List ℤ), 2 ≤ g → 2 ≤ m → (∀ i ∈ d, 2 ≤ i ∧ i ≤ m) →
    (m :: d).sum = 3 * (g : ℤ) - 3 + (m :: d).length →
    let L := (m + 1) :: d
    (2 * (g : ℝ) + L.length - 1) * geometricPsi g (0 :: L) = boundary geometricPsi g L

theorem twice (d : List ℤ) (h : ∀ i ∈ d, 2 ≤ i) : 2 * (d.length : ℤ) ≤ d.sum := by
  induction d with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hy := ih fun i hi => h i (by simp [hi])
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.sum_cons]
    omega

private theorem no_rational (L : List ℤ) (hL : ∀ k ∈ L, 2 ≤ k) (I : Finset ℕ) :
    P.psi 0 (List.replicate 2 0 ++ WP.selected L I) = 0 := by
  have h := twice (WP.selected L I) fun k hk =>
    hL k ((WP.selected_partition_perm L I).mem_iff.mp (List.mem_append_left _ hk))
  apply P.vanish
  right
  right
  simp only [List.sum_append,List.sum_replicate,smul_zero,zero_add,List.length_append,
    List.length_replicate,Nat.cast_zero,Nat.cast_add]
  omega

theorem numerical_boundary (g : ℕ) (hg : 2 ≤ g) (L : List ℤ) (hL : ∀ k ∈ L, 2 ≤ k) :
    (2 * (g : ℝ) + L.length - 1) * P.psi g (0 :: L) = boundary P.psi g L := by
  rw [integrated_first_kdv_all_signed P g (by omega) L,boundary]
  congr 2
  change (∑ j ∈ Finset.range (g + 1), cut P.psi g L j) = _
  symm
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_Ioo] at hj
    exact Finset.mem_range.mpr (by omega)
  intro j hj hn
  rw [Finset.mem_range] at hj
  rw [Finset.mem_Ioo] at hn
  unfold cut
  apply Finset.sum_eq_zero
  intro I _
  rcases (show j = 0 ∨ g - j = 0 by omega) with h|h
  · rw [h,no_rational P L hL,zero_mul]
  rw [h,no_rational P L hL,mul_zero]

def Lower (g : ℕ) := ∀ j < g, ∀ d : List ℤ, geometricPsi j d = P.psi j d

theorem lower_boundary (g : ℕ) (hg : 2 ≤ g) (ih : Lower P g) (L : List ℤ) :
    boundary geometricPsi g L = boundary P.psi g L := by
  rw [boundary,boundary,ih (g - 1) (by omega)]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ioo] at hj
  apply Finset.sum_congr rfl
  intro I _
  rw [ih j hj.2,ih (g - j) (by omega)]

end Descendant

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
