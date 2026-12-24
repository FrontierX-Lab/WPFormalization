import Papers.WP.Proof.External.Classical.ActualCurveZeroSchemeDimensionBound
import Papers.WP.Proof.AlgebraicGeometry.ActualSurfaceMixedDegreeFromRestrictions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Surface index from restrictions of ordinary and dual sections

For the ray with zero intersection against the reference ample divisor,
the ordinary restrictions have degree zero. The dual restrictions have
fixed degree bounded by the degree of the canonical class on the curve.
Point evaluations bound both spaces uniformly along the whole ray.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry

namespace WP.NefFoundations

/-- Regular equations for the zero scheme of each nonzero restricted section,
with the actual cycle degree uniformly bounded by d. -/
def RestrictedSectionZeros (K : Type) [Field K] (V : ModuleCat.{0} K) (d : ℕ) : Prop :=
  ∃ (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of K)) (_ : IsProper p)
    (x : Fin (d + 1) ↪ X) (ev : Fin (d + 1) → V →ₗ[K] K)
    (ι : Type) (U : ι → X.affineOpens) (hdim : ∀ a, Ring.KrullDimLE 1 Γ(X, U a))
    (hU : ∀ y : X, ∃ a, y ∈ (U a).1),
    ∀ v : V, v ≠ 0 →
      ∃ (I : X.IdealSheafData) (t : ∀ a, Γ(X, U a))
        (ht : ∀ a, IsRegular (t a)) (he : ∀ a, I.ideal (U a) = Ideal.span {t a}),
        letI := actualCurveCartierCut_finite I p U hdim t ht he hU
        actualProperCycleDegree p (actualFiniteClosedSubschemeCycle I.subschemeι p) ≤ (d : ℤ) ∧
        ∀ j, ev j v = 0 → x j ∈ Set.range I.subschemeι

variable {K : Type} [Field K]

/-- Geometric zero-scheme data imply a rank bound for the restricted vector space. -/
theorem RestrictedSectionZeros.finrank_le {V : ModuleCat.{0} K} {d : ℕ}
    (h : RestrictedSectionZeros K V d) : Module.finrank K V ≤ d + 1 := by
  obtain ⟨X, p, hp, x, ev, ι, U, hdim, hU, hzero⟩ := h
  exact sectionRank_le_of_regular_curve_cuts p x ev U hdim hU hzero

/-- The only cohomological inputs on the twists are Euler characteristic, a
left-nondegenerate duality pairing for H², and regular section restrictions.
The degree bound on dual zero schemes is independent of the twist. -/
def SurfaceRayRestrictions (K : Type) [Field K] (χ : ℕ → ℕ → ℝ) (a b : ℕ) : Prop :=
  ∃ d : ℕ, ∀ m : ℕ, ∃ (H₀ H₁ H₂ W : ModuleCat.{0} K)
    (_ : Module.Finite K W) (pair : H₂ →ₗ[K] Module.Dual K W),
    χ (b * m) (a * m) =
      (Module.finrank K H₀ : ℝ) - Module.finrank K H₁ + Module.finrank K H₂ ∧
    (∀ v, (∀ w, pair v w = 0) → v = 0) ∧
    RestrictedSectionZeros K H₀ 0 ∧ RestrictedSectionZeros K W d

/-- Uniform boundedness, even though the number of sections and the
cohomology groups may change with the twist. -/
theorem SurfaceRayRestrictions.uniform {χ : ℕ → ℕ → ℝ} {a b : ℕ}
    (h : SurfaceRayRestrictions K χ a b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, χ (b * m) (a * m) ≤ M := by
  obtain ⟨d, hd⟩ := h
  refine ⟨(d : ℝ) + 2, by positivity, ?_⟩
  intro m
  obtain ⟨H₀, H₁, H₂, W, hW, pair, hχ, hpair, h₀, h₂⟩ := hd m
  have hinj : Function.Injective pair := by
    apply (injective_iff_map_eq_zero pair).mpr
    intro v hv
    apply hpair v
    intro w
    rw [hv]
    rfl
  have ht : Module.finrank K H₂ ≤ Module.finrank K W := by
    have hx := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Subspace.dual_finrank_eq] at hx
    exact hx
  have hb₀ : (Module.finrank K H₀ : ℝ) ≤ 1 := by exact_mod_cast h₀.finrank_le
  have hb₂ : (Module.finrank K H₂ : ℝ) ≤ (d : ℝ) + 1 := by
    exact_mod_cast ht.trans h₂.finrank_le
  rw [hχ]
  linarith only [hb₀, hb₂, Nat.cast_nonneg (α := ℝ) (Module.finrank K H₁)]

/-- The surface mixed-degree inequality follows from curve first differences,
section zero schemes and duality. No Euler growth assumption is needed. -/
theorem actualSurfaceMixedDegree_from_section_zeros (χ : ℕ → ℕ → ℝ)
    (u v : ℝ) (a b : ℕ) (c : ℝ) (ha : 0 < a)
    (hX : ∀ i j : ℕ, χ (i + 1) j = χ i j + u + (a : ℝ) * i - (b : ℝ) * j)
    (hY : ∀ i j : ℕ, χ i (j + 1) = χ i j + v - (b : ℝ) * i + c * j)
    (h : SurfaceRayRestrictions K χ a b) :
    (a : ℝ) * c ≤ (b : ℝ) ^ 2 := by
  obtain ⟨M, hm, hb⟩ := h.uniform
  apply actualSurfaceMixedDegree_from_restrictions χ u v M a b c ha hm hX hY
  intro m
  exact (hb m).trans (le_mul_of_one_le_right hm (by simp))

end WP.NefFoundations
