import Papers.WP.Proof.External.Classical.ActualIntrinsicIntersectionForm

/-! A pure degree on one generated ray evaluates the leading form of
two other rays. The three positive powers need not coincide. -/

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

variable {L M : W.Modules} {m s u k d : ℕ}
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)

include hl hm

theorem ray_diagonal_ranks (q : W ⟶ Spec (CommRingCat.of K)) (P : W.Modules)
    (hu : u ≤ m) (s k n : ℕ) :
    diagonalRanks (u * k) ((m - u) * k) (ranks q P (ray L M m s) (ray L M 0 s) n) =
      diagonalRanks (s * m) 0 (ranks q P (ray L M u k) (ray L M u k) n) := by
  funext i j
  simp only [diagonalRanks, Nat.zero_mul]
  have h₀ (A B D : W.Modules) (t : ℕ) :
      ranks q P A B n t 0 = ranks q P A D n t 0 := rfl
  have h₁ : s * (u * k * i) * m = k * (s * m * i) * u := by ring
  have h₂ : s * (u * k * i) + s * ((m - u) * k * i) = k * (s * m * i) + k * 0 := by
    rw [← Nat.mul_add, ← Nat.add_mul, ← Nat.add_mul, Nat.add_sub_of_le hu]
    ring
  rw [h₀ (ray L M u k) (ray L M u k) (ray L M 0 k), ray_ranks q P hl hm m s,
    ray_ranks q P hl hm u k, h₁, h₂]

theorem intrinsic_sample
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (hw : topologicalKrullDim W ≤ ↑d)
    (h₁ : HasGeneratedCharts q (ray L M m s)) (h₂ : HasGeneratedCharts q (ray L M 0 s))
    (hu : u ≤ m) (h₃ : HasGeneratedCharts q (ray L M u k)) :
    intrinsic q (ray L M m s) (ray L M 0 s) (slope (u * k) ((m - u) * k) ^ d) =
      ((s * m : ℕ) : ℝ) ^ d * mixedDegree q (ray L M u k) (ray L M u k) d 0 := by
  obtain ⟨n, hx, hy⟩ := ((intrinsic_diagonal h₂ h₁ h₂ hw (u * k) ((m - u) * k)).and
    (intrinsic_diagonal h₂ h₃ h₃ hw (s * m) 0)).exists
  rw [ray_diagonal_ranks hl hm q _ hu] at hx
  rw [intrinsic_axis] at hy
  exact hx.symm.trans hy


end GradedSections
end WP.NefFoundations
