import Papers.WP.Proof.External.Classical.ActualCartierAxisOnCurves

/-! Comparison at the last integral curve. In degree one both sides
are the finite length of the moved divisor. -/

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

variable {B : Type} [CommRing B] [Algebra ℝ B] {x : B} {J : CartierPairing B q}
    {L : W.Modules} {t : T ⟶ W} {R S : Scheme.{0}} {d : ℕ}
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (hl : HasGeneratedCharts q L) (hx : J.represents L x)
    (hw : topologicalKrullDim W ≤ ↑d)

include hl hx hw

theorem axis_on_curve [IsIntegral T] [IsClosedImmersion t]
    (hd : topologicalKrullDim T ≤ 1) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, diff (flagRanks q (lineDual L) L L t n) (m + 1) 0 =
      J.integral t (x ^ (m + 1)) := by
  let z := genericPoint T
  obtain ⟨V, hz, hv⟩ := hl (t z)
  let _ : Nonempty V := ⟨⟨t z, hz⟩⟩
  have h := hl.cover.pullback t
  obtain ⟨R, i, hc, ⟨e⟩, _, hm⟩ := exists_moving_divisor_in_chart (q := t ≫ q)
    h.frames h.generated (𝟙 T) hd (t ⁻¹ᵁ V) z hz
  have hb : topologicalKrullDim R ≤ 0 := by
    simpa using cartier_dimension_drop i (h.frames.ideal_equations e) (n := 0) (by simpa using hd)
  let _ : IsFinite ((i ≫ t) ≫ q) := actualProperZeroDimensional_isFinite _ hb
  let C : SurfacePointCut q := ⟨R, i ≫ t, inferInstance, inferInstance⟩
  have hr : Set.range C.i ⊆ (V : Set W) := by
    rintro _ ⟨y, rfl⟩
    exact hm ⟨⟨i y, rfl⟩, ⟨y, rfl⟩⟩
  have ht := top_point hl.cover.frames hl.cover.frames hl.cover.frames C m 0 0 0
  have ho := grid_terminal hl hl hl C hv hr
  filter_upwards [grid_left hl hl hl hw ho e m 0, ht] with n hn he
  have h₀ (f : ℕ → ℕ → ℝ) : translateGrid 0 0 f = f := by
    funext b c
    simp [translateGrid]
  rw [h₀] at he
  rw [← hn, he]
  cases m with
  | zero =>
    rw [pow_succ', pow_zero, ← hx t i (h.frames.ideal_equations e) ⟨e⟩, J.unit]
    rfl
  | succ m =>
    rw [curve_power_zero hx hl.cover hd m]
    simp


end GradedSections
end WP.NefFoundations
