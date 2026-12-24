import Papers.WP.Proof.External.Classical.ActualBertiniMixedSection

/-! Closing the flag construction from the two ambient line systems. -/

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

variable {J : CartierPairing A q} {x y : A} {I : A →ₗ[ℝ] ℝ} {r : ℝ}
  [CharZero K] [IsAlgClosed K] [Uncountable K]

/-- No slice, auxiliary ample power, prime-direction or Bertini input is needed.
The mixed middle number controls the dimension of every successive intersection. -/
theorem PencilFlagAt.of_generated_charts [IsProper q] [IsIntegral W]
    (C : InverseLineClasses J) (hl : HasSectionCover L) (hm : HasGeneratedCharts q M)
    (hL : C.classOf L = x) (hM : C.classOf M = y)
    (hr : J.integral (𝟙 W) = r • I) (hr' : r ≠ 0)
    {d : ℕ} (hW : topologicalKrullDim W ≤ ↑d) {m k : ℕ}
    (hk : 1 ≤ k) (hd : k < d)
    (hz : I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0) :
    PencilFlagAt q L M m 1 0 1 d k :=
  .of_integral_sections C hl hm hL hM hr hr' hW hk hd (n := 1) zero_lt_one hz
    (hm.mixed_integral_sections hl zero_lt_one m)
    (hm.mixed_integral_sections hl zero_lt_one 0)

end WP.NefFoundations
