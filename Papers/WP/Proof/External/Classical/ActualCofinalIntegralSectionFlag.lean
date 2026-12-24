import Papers.WP.Proof.External.Classical.ActualMixedSliceFromIntegralSections

/-! Recover the precise nonzero one-parameter flag test from integral sections. -/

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

open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {J : CartierPairing A q} {x y : A}
    {T R S : Scheme.{0}} {t : T ⟶ W}

variable [IsProper q] [Infinite K] [IsIntegral W] {I : A →ₗ[ℝ] ℝ} {r : ℝ}

/-- The missing input is restricted to ordinary integral sections of
the two indicated inverse systems. They need not be chosen compatibly.
No prior flags, dimension lower bounds, or degree calculations are needed. -/
theorem PencilFlagAt.of_integral_sections (C : InverseLineClasses J)
    (hl : HasSectionCover L) (hm : HasGeneratedCharts q M)
    (hL : C.classOf L = x) (hM : C.classOf M = y)
    (hr : J.integral (𝟙 W) = r • I) (hr' : r ≠ 0)
    {d : ℕ} (hW : topologicalKrullDim W ≤ ↑d) {m k n : ℕ}
    (hk : 1 ≤ k) (hd : k < d) (hn : 0 < n)
    (hz : I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0)
    (sl : IntegralSectionsAboveCurve (pencilInverseLine L M m 1 n))
    (sm : IntegralSectionsAboveCurve (pencilInverseLine L M 0 1 n)) :
    PencilFlagAt q L M m 1 0 1 d k := by
  have ha : J.represents (pencilInverseLine L M m 1 n)
      ((n : ℝ) • ((m : ℝ) • x + y)) := by
    intro T U t i _ _
    simpa only [Nat.cast_one, one_smul] using
      C.pencil hl.frames hm.cover.frames hL hM m 1 n t i
  have hb : J.represents (pencilInverseLine L M 0 1 n) ((n : ℝ) • y) := by
    intro T U t i _ _
    simpa only [Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, zero_add] using
      C.pencil hl.frames hm.cover.frames hL hM 0 1 n t i
  have ge : HasGeneratedCharts q (pencilInverseLine L M 0 1 n) := by
    unfold pencilInverseLine
    rw [Nat.mul_zero, Nat.mul_one]
    intro u
    obtain ⟨V, hv, e⟩ := hm u
    exact ⟨V, hv, e.positive hm.cover.frames hn⟩
  refine ⟨n, hn, .of_integral_sections ha hb C.represents_zero (hl.pencil hm.cover m 1 n)
    ge sl sm ?_ ?_⟩
  · rw [show d - (k + 1) + (k - 1) + 2 = d by omega]
    exact hW
  rw [show d - (k + 1) + 1 = d - k by omega, show k - 1 + 1 = k by omega,
    hr, smul_pow, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add,
    show d - k + k = d by omega, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')) (mul_ne_zero hr' hz)

end WP.NefFoundations
