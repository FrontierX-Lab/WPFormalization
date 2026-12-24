import Papers.WP.Proof.External.Classical.ActualGeometricCartierPower

/-! Comparison of a pure sample with its reindexing only needs equality
of the section counts on one arithmetic progression. -/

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
open scoped Topology

variable {B : Type} [CommRing B] [Algebra ℝ B] {I : B →ₗ[ℝ] ℝ} {x y : B}
    {L M : W.Modules} {u k d n : ℕ} {a : ℝ}
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)

theorem limit_dilation {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun j : ℕ => f j / (j : ℝ) ^ d) atTop (𝓝 c)) (hn : 0 < n) :
    Tendsto (fun j : ℕ => f (j * n) / (j : ℝ) ^ d) atTop (𝓝 ((n : ℝ) ^ d * c)) := by
  have ht : Tendsto (fun j => j * n) atTop atTop :=
    tendsto_atTop.2 fun N => eventually_multiple (eventually_ge_atTop N) hn
  apply ((h.comp ht).const_mul ((n : ℝ) ^ d)).congr'
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Function.comp_apply, Nat.cast_mul, mul_pow]
  field_simp

include hl hm in
theorem interior_sections_power (hn : 0 < n) (hu : 0 < u) (k j : ℕ) :
    sections q (ray L (ray M L n 1) (reindex n u) k) j =
      sections q (ray L M u k) (j * n) := by
  rw [sections_ray q hl (hm.pencil hl n 1 1), interior_sections hl hm hn hu,
    sections_ray q hl hm u n, sections_ray q hl hm u k, Nat.mul_right_comm j k n]

theorem degree_dilation
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (hw : topologicalKrullDim W ≤ ↑d) (hn : 0 < n)
    (h₁ : HasGeneratedCharts q L) (h₂ : HasGeneratedCharts q M)
    (h : ∀ j : ℕ, sections q L j = sections q M (j * n)) :
    (mixedDegree q L L d 0 : ℝ) = (n : ℝ) ^ d * mixedDegree q M M d 0 := by
  have ht := pure_volume h₁ hw
  simp only [h] at ht
  have he := tendsto_nhds_unique ht (limit_dilation (pure_volume h₂ hw) hn)
  rw [← mul_div_assoc] at he
  exact (div_left_inj' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))).mp he


end GradedSections
end WP.NefFoundations
