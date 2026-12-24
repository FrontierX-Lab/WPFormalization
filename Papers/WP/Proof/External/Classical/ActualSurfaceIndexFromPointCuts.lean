import Papers.WP.Proof.External.Classical.ActualSurfaceIndexFromSectionZeros

/-!
# The surface inequality from point cuts and section restrictions

For O(-iX+jY) the X-curve term has two differences, given by the X² and
XY cuts. The Y-curve term is needed only on the axis i=0, and there its
difference is the Y² cut. Commuting differences gives the other Y-terms.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry

namespace WP.NefFoundations

variable {K : Type} [Field K] {T : Scheme.{0}}

/-- A zero-dimensional scheme embedded in the proper ambient scheme. -/
structure SurfacePointCut (p : T ⟶ Spec (CommRingCat.of K)) where
  terminal : Scheme.{0}
  i : terminal ⟶ T
  closed : IsClosedImmersion i
  finite : IsFinite (i ≫ p)

variable {p : T ⟶ Spec (CommRingCat.of K)}

/-- The rank counts embedded multiplicities and residue degrees. -/
def SurfacePointCut.rank (C : SurfacePointCut p) : ℕ :=
  (C.i ≫ p).finrank default

/-- Push the finite fundamental cycle into the ambient scheme. -/
def SurfacePointCut.cycle (C : SurfacePointCut p) : AlgebraicCycle T ℤ := by
  letI := C.closed
  letI := C.finite
  exact actualFiniteClosedSubschemeCycle C.i p

theorem SurfacePointCut.degree_eq [IsProper p] (C : SurfacePointCut p) :
    actualProperCycleDegree p C.cycle = (C.rank : ℤ) := by
  let := C.closed
  let := C.finite
  let : Flat (C.i ≫ p) := actualFiniteOverField_flat _
  exact actualFiniteClosedSubschemeCycle_degree C.i p default

theorem SurfacePointCut.rank_pos (C : SurfacePointCut p) (h : Nonempty C.terminal) :
    0 < C.rank := by
  obtain ⟨z⟩ := h
  let := C.finite
  let : Flat (C.i ≫ p) := actualFiniteOverField_flat _
  have hh := (C.i ≫ p).one_le_finrank_map z
  rw [show (C.i ≫ p) z = default from Subsingleton.elim _ _] at hh
  exact hh

/-- Additive Euler identities on the surface, the X-curve, and the Y-axis.
The last three point terms are lengths of twists of finite schemes. -/
def SurfacePointDifferences (χ : ℕ → ℕ → ℝ) (a b c : ℕ) : Prop :=
  ∃ (A : ℕ → ℕ → ℝ) (B : ℕ → ℝ),
    (∀ i j, χ i j = χ (i + 1) j + A i j) ∧
    (∀ i j, A i j = A (i + 1) j + a) ∧
    (∀ i j, A i (j + 1) = A i j + b) ∧
    (∀ j, χ 0 (j + 1) = χ 0 j + B j) ∧
    ∀ j, B (j + 1) = B j + c

/-- The mixed coefficient in both directions is the same point cut. -/
theorem SurfacePointDifferences.first_differences {χ : ℕ → ℕ → ℝ} {a b c : ℕ}
    (h : SurfacePointDifferences χ a b c) :
    ∃ u v : ℝ,
      (∀ i j : ℕ, χ (i + 1) j = χ i j + u + (a : ℝ) * i - (b : ℝ) * j) ∧
      ∀ i j : ℕ, χ i (j + 1) = χ i j + v - (b : ℝ) * i + (c : ℝ) * j := by
  obtain ⟨A, B, ha, hax, hay, hb, hby⟩ := h
  have hA (i j : ℕ) : A i j = A 0 0 - (a : ℝ) * i + (b : ℝ) * j := by
    induction i with
    | zero =>
      induction j with
      | zero => simp
      | succ j ih =>
        rw [hay, Nat.cast_succ]
        linarith only [ih]
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih, hax i j]
  have hB (j : ℕ) : B j = B 0 + (c : ℝ) * j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hby, Nat.cast_succ]
      linarith only [ih]
  refine ⟨-A 0 0, B 0, ?_, ?_⟩
  · intro i j
    linarith only [ha i j, hA i j]
  · intro i j
    induction i with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      linarith only [hb j, hB j]
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih, ha i j, ha i (j + 1), hay i j]

/-- Geometric inputs for three consecutive mixed degrees on the cover.
The scale is common to all cuts on the same surface. -/
def SurfaceCycleSectionCut (K : Type) [Field K] (M : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ (T : Scheme.{0}) (p : T ⟶ Spec (CommRingCat.of K)) (_ : IsProper p)
    (X Y Z : SurfacePointCut p) (s : ℝ) (χ : ℕ → ℕ → ℝ),
    Nonempty X.terminal ∧ 0 < s ∧
    (actualProperCycleDegree p X.cycle : ℝ) = s * M (k - 1) ∧
    (actualProperCycleDegree p Y.cycle : ℝ) = s * M k ∧
    (actualProperCycleDegree p Z.cycle : ℝ) = s * M (k + 1) ∧
    SurfacePointDifferences χ X.rank Y.rank Z.rank ∧
    SurfaceRayRestrictions K χ X.rank Y.rank

/-- Teissier for one pair of moving classes, before closure and descent. -/
theorem SurfaceCycleSectionCut.teissier {M : ℕ → ℝ} {k : ℕ}
    (h : SurfaceCycleSectionCut K M k) : M (k - 1) * M (k + 1) ≤ M k ^ 2 := by
  obtain ⟨T, p, hp, X, Y, Z, s, χ, hx, hs, h₁, h₂, h₃, hD, hR⟩ := h
  rw [X.degree_eq, Int.cast_natCast] at h₁
  rw [Y.degree_eq, Int.cast_natCast] at h₂
  rw [Z.degree_eq, Int.cast_natCast] at h₃
  obtain ⟨u, v, hX, hY⟩ := hD.first_differences
  have hd := actualSurfaceMixedDegree_from_section_zeros χ u v X.rank Y.rank Z.rank
    (X.rank_pos hx) hX hY hR
  rw [h₁, h₂, h₃, mul_mul_mul_comm, ← sq, mul_pow s (M k) 2] at hd
  exact le_of_mul_le_mul_left hd (pow_pos hs 2)

end WP.NefFoundations
