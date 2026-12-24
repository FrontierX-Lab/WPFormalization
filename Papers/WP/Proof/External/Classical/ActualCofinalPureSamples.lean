import Papers.WP.Proof.External.Classical.ActualPureRaySample

/-! Only d+1 pure-ray degrees have to be compared with the target
intersection pairing. All later mixed coefficients use interpolation. -/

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
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (hw : topologicalKrullDim W ≤ ↑d)

include hl hm hw

theorem mixed_of_pure {v : Fin (d + 1) → ℕ} (hv : Function.Injective v)
    (h : ∀ j, PureSample q L M I x y a d (v j))
    (h₁ : HasGeneratedCharts q (ray L M m s)) (h₂ : HasGeneratedCharts q (ray L M 0 s))
    (hu : ∀ j, v j < m) (i : ℕ) (hi : i ≤ d) :
    (mixedDegree q (ray L M m s) (ray L M 0 s) (d - i) i : ℝ) =
      (s : ℝ) ^ d * a * I (((m : ℝ) • x + y) ^ (d - i) * y ^ i) := by
  have hr : Function.Injective (fun j => parameter m (v j)) :=
    fun j l e => hv (parameter_injective (hu j) (hu l) e)
  have he := moment_interpolate hr (fun j =>
    (h j).evaluate hl hm hw h₁ h₂ (hu j)) (d - i) (Nat.sub_le d i)
  rw [Nat.sub_sub_self hi, intrinsic_monomial, LinearMap.smul_apply, smul_eq_mul] at he
  exact he

theorem cofinal_of_pure {v : Fin (d + 1) → ℕ} (hv : Function.Injective v)
    (ha : a ≠ 0) (h : ∀ j, PureSample q L M I x y a d (v j))
    (g : GeneratedPower q M)
    (hg : ∀ N : ℕ, ∃ m s : ℕ, N ≤ m ∧ 0 < s ∧ HasGeneratedCharts q (ray L M m s)) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
      I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 →
        ScaledInterpolatingCartierSlice K
          (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k := by
  intro N
  obtain ⟨m, hn, s, hs, h₁, h₂⟩ := synchronize_rays hl hm g hg
    (max N (Finset.univ.sup v + 1))
  have hu (j) : v j < m := lt_of_lt_of_le
    (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))) ((le_max_right _ _).trans hn)
  have hz := mul_ne_zero (pow_ne_zero d (Nat.cast_ne_zero (R := ℝ) |>.mpr hs.ne')) ha
  exact ⟨m, (le_max_left _ _).trans hn, fun _ hk hd hμ =>
    scaled_cut_of_mixed h₁ h₂ hw hk hd hz hμ (mixed_of_pure hl hm hw hv h h₁ h₂ hu)⟩


end GradedSections
end WP.NefFoundations
