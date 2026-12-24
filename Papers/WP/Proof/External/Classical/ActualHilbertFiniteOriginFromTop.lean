import Papers.WP.Proof.External.Classical.ActualPrimitiveHilbertTable

/-! A nonzero leading degree forces a finite origin rank somewhere in
every block of d+1 sufficiently large twists. -/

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


theorem PrimitiveHilbert.finite_origin (h : PrimitiveHilbert q P L M J z x y d)
    (hz : J d (z ^ d) ≠ 0) {p : ℕ → Prop} (hp : ∀ᶠ n : ℕ in atTop, p n) :
    ∃ n : ℕ, p n ∧ Module.Finite K (globalSpace q ((powerStep P n).obj (unit W))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.and (h 0 0))
  by_contra! hf
  let f := ∑ i ∈ Finset.range (d + 1), powerTable (J i) ((N + d) • z) z 0 i
  have hh : diff f d 0 = 0 := by
    apply Eq.trans _ (diff_zero d 0)
    apply diff_congr
    intro b c hb _
    let n := N + d - b
    obtain ⟨hn, ht⟩ := hN n (by unfold n; omega)
    have ha : (N + d) • z - b • z = n • z := by
      rw [sub_eq_iff_eq_add, ← add_smul, show n + b = N + d by unfold n; omega]
    have hu : ranks q P L M n 0 0 = 0 := by
      change (Module.finrank K (globalSpace q ((powerStep P n).obj (unit W))) : ℝ) = 0
      rw [Module.finrank_of_not_finite (hf n hn), Nat.cast_zero]
    simp only [zero_smul, sub_zero] at ht
    simp only [f, Finset.sum_apply, powerTable, ha, smul_zero, sub_zero]
    exact ht.symm.trans hu
  have he : diff f d 0 = (d.factorial : ℝ) * J d (z ^ d * (0 : A) ^ 0) :=
    leading_term J _ _ _ rfl
  rw [pow_zero, mul_one, hh] at he
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)) hz he.symm

end Bivariate
end WP.NefFoundations
