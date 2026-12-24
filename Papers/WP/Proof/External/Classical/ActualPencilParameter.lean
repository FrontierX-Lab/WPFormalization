import Papers.WP.Proof.External.Classical.ActualDegreePolynomial

/-! The pencil parameter determined by a pure intermediate ray. -/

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


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


open Filter
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

variable {m u v : ℕ}

def parameter (m u : ℕ) := (u : ℝ) / ((m - u : ℕ) : ℝ)

theorem parameter_injective (hu : u < m) (hv : v < m)
    (e : parameter m u = parameter m v) : u = v := by
  have h₁ : ((m - u : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hu).ne'
  have h₂ : ((m - v : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hv).ne'
  have h := (div_eq_div_iff h₁ h₂).mp e
  rw [Nat.cast_sub hu.le, Nat.cast_sub hv.le] at h
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hu).ne'
  exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hm (by linarith))

theorem parameter_scale (hu : u < m) :
    ((m - u : ℕ) : ℝ) * parameter m u = u := by
  have h : ((m - u : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hu).ne'
  exact mul_div_cancel₀ _ h

theorem parameter_slope (hu : u < m) (k : ℕ) :
    slope (u * k) ((m - u) * k) =
      (((m - u : ℕ) : ℝ) * k) • (parameter m u • X₁ + X₂) := by
  rw [slope, Nat.cast_mul, Nat.cast_mul, smul_add, smul_smul,
    mul_right_comm _ _ (parameter m u), parameter_scale hu]

theorem parameter_ray {A : Type} [CommRing A] [Algebra ℝ A] (x y : A) (hu : u < m) :
    ((m - u : ℕ) : ℝ) • (parameter m u • ((m : ℝ) • x + y) + y) =
      (m : ℝ) • ((u : ℝ) • x + y) := by
  rw [smul_add, smul_smul, parameter_scale hu, smul_add, smul_add, smul_comm (u : ℝ) (m : ℝ),
    add_assoc, ← add_smul, Nat.cast_sub hu.le, show (u : ℝ) + (m - u) = m by ring]


end GradedSections
end WP.NefFoundations
