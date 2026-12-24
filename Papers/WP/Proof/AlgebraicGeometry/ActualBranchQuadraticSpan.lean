import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNormalizationTransfer

/-! The two generators of a nodal chart obey the same monic quadratic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem quadratic_powers {x y : B} {s d : A} (hs : algebraMap A B s = x + y)
    (hd : algebraMap A B d = x * y) (n : ℕ) :
    x ^ n ∈ Submodule.span A ({1, x} : Set B) ∧
    y ^ n ∈ Submodule.span A ({1, x} : Set B) := by
  let M := Submodule.span A ({1, x} : Set B)
  have h₁ : (1 : B) ∈ M := Submodule.subset_span (by simp)
  have hx : x ∈ M := Submodule.subset_span (by simp)
  have hs' : x + y ∈ M := by
    have h := M.smul_mem s h₁
    rwa [Algebra.smul_def, hs, mul_one] at h
  have hd' : x * y ∈ M := by
    have h := M.smul_mem d h₁
    rwa [Algebra.smul_def, hd, mul_one] at h
  have hm (z : B) (hz : z ∈ M) : x * z ∈ M := by
    induction hz using Submodule.span_induction with
    | mem b hb =>
      rcases hb with rfl | hb
      · rwa [mul_one]
      obtain rfl : b = x := hb
      have h := M.smul_mem s hx
      rw [Algebra.smul_def, hs, add_mul, mul_comm y] at h
      exact (M.add_mem_iff_left hd').mp h
    | zero => rw [mul_zero]; exact M.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact M.add_mem ha hb
    | smul a b _ hb => rw [mul_smul_comm]; exact M.smul_mem a hb
  have hn (z : B) (hz : z ∈ M) : y * z ∈ M := by
    have h := M.smul_mem s hz
    rw [Algebra.smul_def, hs, add_mul] at h
    exact (M.add_mem_iff_right (hm z hz)).mp h
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨h₁, h₁⟩
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact ⟨hm _ ih.1, hn _ ih.2⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
