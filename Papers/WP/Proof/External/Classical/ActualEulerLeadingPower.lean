import Papers.WP.Proof.External.Classical.ActualEulerPowerStep

/-! Only the leading intersection power survives a full set of mixed differences. -/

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

variable {x y : A}

private theorem sum_top (I : A →ₗ[ℝ] ℝ) (z w : A) {b c d n : ℕ}
    (hn : n ≤ d + 1)
    (ih : ∀ (J : A →ₗ[ℝ] ℝ) (u : A) (i : ℕ), i ≤ d →
      diff (powerTable J u x y i) b c =
        if i = d then (d.factorial : ℝ) * J (x ^ b * y ^ c) else 0) :
    (∑ i ∈ Finset.range n, diff (powerTable (coefficient I w n i) z x y i) b c) =
      if n = d + 1 then ((d + 1).factorial : ℝ) * I (x ^ b * y ^ c * w) else 0 := by
  have hz (a e : ℕ) (ha : a ≤ d) :
      (∑ i ∈ Finset.range a, diff (powerTable (coefficient I w e i) z x y i) b c) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [ih _ _ _ (by omega), ite_eq_right (by omega)]
  split_ifs with he
  · subst n
    rw [Finset.sum_range_succ, hz _ _ le_rfl, zero_add, ih _ _ _ le_rfl, ite_eq_left rfl,
      coefficient_top, Nat.factorial_succ, Nat.cast_mul]
    ring
  · exact hz _ _ (by omega)

theorem diff_power (I : A →ₗ[ℝ] ℝ) (z x y : A) {d b c : ℕ} (he : b + c = d)
    (n : ℕ) (hn : n ≤ d) :
    diff (powerTable I z x y n) b c =
      if n = d then (d.factorial : ℝ) * I (x ^ b * y ^ c) else 0 := by
  induction d generalizing b c n I z with
  | zero =>
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    have hn' : n = 0 := by omega
    simp [diff, powerTable, hb, hc, hn']
  | succ d ih =>
    cases b with
    | zero =>
      cases c with
      | zero => omega
      | succ c =>
        rw [← diff_stepY, power_stepY, diff_sum]
        rw [sum_top I (z - y) y hn (fun J u => ih J u (by omega)), pow_succ, mul_assoc]
    | succ b =>
      rw [← diff_stepX, power_stepX, diff_sum]
      rw [sum_top I (z - x) x hn (fun J u => ih J u (by omega))]
      rw [show x ^ b * y ^ c * x = x ^ (b + 1) * y ^ c by ring]

end Bivariate
end WP.NefFoundations
