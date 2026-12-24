import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.GradedAlgebra.Basic

/-! Transport the homogeneous equations and the covering identities
through two components of a family of section-ring comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A T B : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing T] [CommRing B] [Algebra T B] [Algebra R B]
    {G : ℕ → Submodule R A} {H : ℕ → Submodule T B} [GradedAlgebra H]
    {d m : ℕ} (v : G d → H d) (w : G (m • d) → H (m • d))

/-- An identity in a high component is detected by pairs of test
homomorphisms respecting the two specified degrees. -/
def actualPowerTestsDetect : Prop :=
  ∀ l, d ≤ l → ∀ z ∈ H l,
    (∀ (P : Type) [CommRing P] [Algebra R P] (f : A →ₐ[R] P) (g : B →ₐ[R] P),
      (∀ x, g (v x).val = f x.val) → (∀ x, g (w x).val = f x.val) → g z = 0) →
      z = 0

section Evaluation

variable [Algebra R T] [IsScalarTower R T B]

private theorem evaluation {ι : Type} (x : ι → H d) {n : ℕ} (p : MvPolynomial ι R)
    (hp : p.IsHomogeneous n) : aeval (fun i => (x i).val) p ∈ H (n • d) := by
  let W (k : ℕ) := (H k).restrictScalars R
  have hW (l : ℕ) : W d ^ l ≤ W (l • d) := by
    induction l with
    | zero =>
      rw [pow_zero, zero_smul, Submodule.one_le]
      exact SetLike.one_mem_graded H
    | succ l ih =>
      rw [pow_succ, succ_nsmul, Submodule.mul_le]
      intro a ha b hb
      exact SetLike.mul_mem_graded (show a ∈ H (l • d) from ih ha) (show b ∈ H d from hb)
  let a : MvPolynomial ι R →ₐ[R] B := aeval (fun i => (x i).val)
  have h : (homogeneousSubmodule ι R 1).map a.toLinearMap ≤ W d := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change aeval (fun j => (x j).val) (X i : MvPolynomial ι R) ∈ H d
    rw [aeval_X]
    exact (x i).property
  have hn : (homogeneousSubmodule ι R n).map a.toLinearMap ≤ W (n • d) := by
    rw [← homogeneousSubmodule_one_pow, Submodule.map_pow]
    exact (pow_le_pow_left' h n).trans (hW n)
  exact hn (Submodule.mem_map_of_mem ((mem_homogeneousSubmodule n p).mpr hp))

/-- In particular all positive homogeneous relations on the full
component survive, independently of the choice of a basis. -/
theorem actualPowerTestsDetect_homogeneous (h : actualPowerTestsDetect v w)
    (n : ℕ) (hn : 0 < n) (p : MvPolynomial (G d) R) (hp : p.IsHomogeneous n)
    (hz : aeval (fun i : G d => i.val) p = 0) :
    aeval (fun i => (v i).val) p = 0 := by
  have he : d ≤ n • d := by rw [smul_eq_mul]; exact Nat.le_mul_of_pos_left d hn
  refine h _ he _ (evaluation v p hp) ?_
  intro P _ _ f g hv _
  rw [comp_aeval_apply, funext hv]
  exact (comp_aeval_apply (fun i : G d => i.val) f p).symm.trans
    ((congrArg f hz).trans (map_zero f))

end Evaluation

/-- Applying the first system to each generator and the second to
the coefficients preserves the powers proving coverage. -/
theorem actualPowerTestsDetect_cover {I : Type} [Fintype I]
    (h : actualPowerTestsDetect v w) (s : I → G d) (u : G d) (a : I → G (m • d))
    (ha : ∑ i, (a i).val * (s i).val = u.val ^ (m + 1)) :
    ∑ i, (w (a i)).val * (v (s i)).val = (v u).val ^ (m + 1) := by
  have he : d ≤ (m + 1) • d := by rw [succ_nsmul]; exact Nat.le_add_left _ _
  apply sub_eq_zero.mp
  refine h _ he _ ((H _).sub_mem ?_ (SetLike.pow_mem_graded (m + 1) (v u).property)) ?_
  · rw [succ_nsmul]
    exact Submodule.sum_mem _ fun i _ =>
      SetLike.mul_mem_graded (w (a i)).property (v (s i)).property
  · intro P _ _ f g hv hw
    rw [map_sub, sub_eq_zero]
    simpa only [map_sum, map_mul, map_pow, hw, hv] using congrArg f ha

end WP.AlgebraicGeometry.MarkedCurves
