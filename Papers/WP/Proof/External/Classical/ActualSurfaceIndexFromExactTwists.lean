import Papers.WP.Proof.External.Classical.ActualSurfaceVanishingOnShiftedRay

/-!
# Surface index from restriction sequences

Moving the origin beyond the vanishing threshold gives a nonpositive Euler
characteristic on the entire translated ray. Its quadratic coefficient is
unchanged by this translation.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry

namespace WP.NefFoundations

variable {K : Type} [Field K] {T : Scheme.{0}} {p : T ⟶ Spec (CommRingCat.of K)}

/-- Exactness, effectiveness on the curves and row or column vanishing on
the surface suffice. Neither Serre duality for surfaces nor growth bounds
on Euler characteristics occur as hypotheses. -/
theorem ExactSurfaceTwists.index {X Y Z : SurfacePointCut p}
    (E : ExactSurfaceTwists X Y Z) (hx : Nonempty X.terminal) :
    (X.rank : ℝ) * Z.rank ≤ (Y.rank : ℝ) ^ 2 := by
  have ha := X.rank_pos hx
  by_contra! hp
  obtain ⟨n, hn⟩ := E.zero_high_eventually hp
  obtain ⟨u, v, hX, hY⟩ := E.point_differences.first_differences
  let I := Y.rank * n + 1
  let J := X.rank * n
  let χ := fun i j : ℕ => (E.S (I + i) (J + j)).euler
  let U := u + (X.rank : ℝ) * I - (Y.rank : ℝ) * J
  let V := v - (Y.rank : ℝ) * I + (Z.rank : ℝ) * J
  apply (not_le_of_gt hp)
  apply actualSurfaceMixedDegree_from_restrictions χ U V 0 X.rank Y.rank Z.rank ha le_rfl
  · intro i j
    dsimp only [χ, U]
    rw [← Nat.add_assoc, hX, Nat.cast_add I i, Nat.cast_add J j]
    ring
  · intro i j
    dsimp only [χ, V]
    rw [← Nat.add_assoc, hY, Nat.cast_add I i, Nat.cast_add J j]
    ring
  · intro m
    have h₀ := E.zero_low ha (n + m)
    have h₂ := hn (n + m) (Nat.le_add_right _ _)
    have hi : I + Y.rank * m = Y.rank * (n + m) + 1 := by
      unfold I
      rw [Nat.mul_add]
      omega
    have hj : J + X.rank * m = X.rank * (n + m) := (Nat.mul_add _ _ _).symm
    dsimp only [χ, SurfaceTerms.euler]
    rw [hi, hj, Module.finrank_zero_of_subsingleton (M := (E.S _ _).H₀),
      Module.finrank_zero_of_subsingleton (M := (E.S _ _).H₂)]
    simp

/-- Three actual point schemes on one proper ambient scheme, with scaled
mixed degrees and exact cohomology of the two restrictions. -/
def ExactSurfaceCycleCut (K : Type) [Field K] (M : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ (T : Scheme.{0}) (p : T ⟶ Spec (CommRingCat.of K)) (_ : IsProper p)
    (X Y Z : SurfacePointCut p) (s : ℝ),
    Nonempty X.terminal ∧ 0 < s ∧
    (actualProperCycleDegree p X.cycle : ℝ) = s * M (k - 1) ∧
    (actualProperCycleDegree p Y.cycle : ℝ) = s * M k ∧
    (actualProperCycleDegree p Z.cycle : ℝ) = s * M (k + 1) ∧
    Nonempty (ExactSurfaceTwists X Y Z)

/-- Mixed-degree comparison using the same scale for the three point cycles. -/
theorem ExactSurfaceCycleCut.teissier {M : ℕ → ℝ} {k : ℕ}
    (h : ExactSurfaceCycleCut K M k) : M (k - 1) * M (k + 1) ≤ M k ^ 2 := by
  obtain ⟨T, p, hp, X, Y, Z, s, hx, hs, h₁, h₂, h₃, ⟨E⟩⟩ := h
  rw [X.degree_eq, Int.cast_natCast] at h₁
  rw [Y.degree_eq, Int.cast_natCast] at h₂
  rw [Z.degree_eq, Int.cast_natCast] at h₃
  have hindex := E.index hx
  rw [h₁, h₂, h₃, mul_mul_mul_comm, ← sq, mul_pow s (M k) 2] at hindex
  exact le_of_mul_le_mul_left hindex (pow_pos hs 2)

end WP.NefFoundations
