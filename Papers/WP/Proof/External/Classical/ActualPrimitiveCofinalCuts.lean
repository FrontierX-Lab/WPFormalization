import Papers.WP.Proof.External.Classical.ActualHilbertFiniteOriginFromTop

/-! All directions are tested on the same three primitive lines. The
polynomial, its leading normalization and its auxiliary twist are fixed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

open Filter
variable {P F G H : W.Modules} {d : ℕ}

variable {I : A →ₗ[ℝ] ℝ} {x y z : A} {a : ℝ} {J : ℕ → A →ₗ[ℝ] ℝ}


variable [IsProper q] [IsIntegral W] [CharZero K] [IsAlgClosed K] [Uncountable K]

theorem PrimitiveHilbert.cofinal_cuts (h : PrimitiveHilbert q P L M J z x y d)
    (ht : J d = a • I) (ha : a ≠ 0) (hz : I (z ^ d) ≠ 0)
    (hp : HasUnitFrames P) (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (hv : PrimitiveVanish q P L M d) (hW : topologicalKrullDim W ≤ ↑d)
    (hg : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ s : ℕ, 0 < s ∧
      HasGeneratedCharts q (ray L M m s) ∧ HasGeneratedCharts q (ray L M 0 s)) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
      I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 →
        ScaledInterpolatingCartierSlice K
          (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k := by
  apply cofinal_ambient_cuts (q := q) hW
  intro N
  obtain ⟨m, hn, s, hs, h₁, h₂⟩ := hg N
  have hc : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range (d + 1),
      diff (ranks q P (ray L M m s) (ray L M 0 s) n) (d - i) i =
        (((d.factorial : ℝ) * a) * (s : ℝ) ^ d) * I (((m : ℝ) • x + y) ^ (d - i) * y ^ i) := by
    apply (eventually_all_finset _).mpr
    intro i hi
    rw [Finset.mem_range] at hi
    exact h.ray_difference ht hl hm m s i (by omega)
  have hz' : J d (z ^ d) ≠ 0 := by
    rw [ht, LinearMap.smul_apply, smul_eq_mul]
    exact mul_ne_zero ha hz
  obtain ⟨n, ⟨hnv, hnc⟩, hf⟩ := h.finite_origin hz' ((hv.ray_vanish hl hm m s).and hc)
  have hnz : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  exact ⟨m, hn, P, _, _, n, _, hp, h₁, h₂, hf, hnv,
    mul_ne_zero (mul_ne_zero hnz ha) (pow_ne_zero d hs'),
    fun i hi => hnc i (Finset.mem_range.mpr (by omega))⟩

end Bivariate
end WP.NefFoundations
