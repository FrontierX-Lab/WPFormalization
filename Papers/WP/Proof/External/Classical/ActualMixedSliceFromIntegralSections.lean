import Papers.WP.Proof.External.Classical.ActualNonzeroIntegralFlag

/-! Construct a full mixed slice without assuming a chain or two terminal curves. -/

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

variable [IsProper q] [Infinite K] [IsIntegral W]

/-- One integral-section choice per system above dimension one suffices.
Only the second system needs to generate affine coordinates. -/
theorem MixedCartierFlagSlice.of_integral_sections (hx : J.represents L x)
    (hy : J.represents M y) (ho : J.represents (unit W) 0)
    (hl : HasSectionCover L) (hm : HasGeneratedCharts q M)
    (sl : IntegralSectionsAboveCurve L) (sm : IntegralSectionsAboveCurve M)
    {m n : ℕ} (hd : topologicalKrullDim W ≤ ((m + n + 2 : ℕ) : WithBot ℕ∞))
    (hn : J.integral (𝟙 W) (x ^ (m + 1) * y ^ (n + 1)) ≠ 0) :
    MixedCartierFlagSlice q L M m n := by
  have h : J.integral (𝟙 W) (x ^ m * y ^ n * (x * y * 1)) ≠ 0 := by
    rw [mul_one, mul_mul_mul_comm, ← pow_succ, ← pow_succ]
    exact hn
  obtain ⟨T, t, f, hi, ht, hz⟩ :=
    nonzero_integral_flag hx hy ho hl hm.cover sl sm m n 2 1 hd h
  let _ := f.flag.isClosedImmersion
  have ht' := CartierPairing.above_curve_of_nonzero hx hy ho hl hm.cover hz
  obtain ⟨R, a, ir, ca, _, ⟨da⟩, dr⟩ := sl.cut (q := q) (t := t) (n := 1) ht' ht
  obtain ⟨S, b, isS, cb, _, ⟨db⟩, ds⟩ := sm.cut (q := q) (t := t) (n := 1) ht' ht
  have hc : HasGeneratedCharts (t ≫ q) ((Scheme.Modules.pullback t).obj M) := by
    intro u
    obtain ⟨V, hv, e⟩ := hm (t u)
    exact ⟨t ⁻¹ᵁ V, hv, e.restrict t⟩
  exact .of_two_curves f hl.frames hm.cover.frames a b (by simpa using dr)
    (by simpa using ds) da db (hl.pullback t).generated hc

end WP.NefFoundations
