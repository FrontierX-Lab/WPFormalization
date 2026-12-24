import Papers.WP.Proof.External.Classical.ActualPencilParameter

/-! One pure degree with its own generated power gives one interpolation
point for every later generated pair. -/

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

variable {B : Type} [CommRing B] [Algebra ℝ B] {I : B →ₗ[ℝ] ℝ} {x y : B}
    {L M : W.Modules} {m s u k d : ℕ} {a : ℝ}

def PureSample (q : W ⟶ Spec (CommRingCat.of K)) (L M : W.Modules)
    (I : B →ₗ[ℝ] ℝ) (x y : B) (a : ℝ) (d u : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ HasGeneratedCharts q (ray L M u k) ∧
    (mixedDegree q (ray L M u k) (ray L M u k) d 0 : ℝ) =
      (k : ℝ) ^ d * a * I (((u : ℝ) • x + y) ^ d)

theorem PureSample.evaluate
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (h : PureSample q L M I x y a d u)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (hw : topologicalKrullDim W ≤ ↑d)
    (h₁ : HasGeneratedCharts q (ray L M m s)) (h₂ : HasGeneratedCharts q (ray L M 0 s))
    (hu : u < m) :
    intrinsic q (ray L M m s) (ray L M 0 s) ((parameter m u • X₁ + X₂) ^ d) =
      (((s : ℝ) ^ d * a) • I) ((parameter m u • ((m : ℝ) • x + y) + y) ^ d) := by
  obtain ⟨k, hk, h₃, he⟩ := h
  have hr := intrinsic_sample hl hm hw h₁ h₂ hu.le h₃
  rw [he, parameter_slope hu, smul_pow, map_smul, smul_eq_mul, Nat.cast_mul,
    mul_pow (s : ℝ)] at hr
  have ht := congrArg (fun z => I (z ^ d)) (parameter_ray x y hu)
  simp only [smul_pow, map_smul, smul_eq_mul] at ht
  have hz : ((m - u : ℕ) : ℝ) * k ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hu).ne') (Nat.cast_ne_zero.mpr hk.ne')
  rw [LinearMap.smul_apply, smul_eq_mul]
  apply mul_left_cancel₀ (pow_ne_zero d hz)
  rw [hr, mul_pow]
  linear_combination -(k : ℝ) ^ d * (s : ℝ) ^ d * a * ht


end GradedSections
end WP.NefFoundations
