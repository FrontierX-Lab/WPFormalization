import Papers.WP.Proof.External.Classical.ActualMovableTerminalRestriction

/-! The terminal degrees equal the mixed differences whether the
last Cartier member is in the first or the second pencil. -/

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

variable {L M A : W.Modules} {d : ℕ} {R S : Scheme.{0}} {t : T ⟶ W} {i : R ⟶ T}
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (ha : HasGeneratedCharts q A) (hl : HasGeneratedCharts q L) (hm : HasGeneratedCharts q M)
    (hw : topologicalKrullDim W ≤ ↑d)


variable [IsClosedImmersion t] [IsClosedImmersion i] [IsIntegral R]
    {a b : ℕ} {r : ℝ} {X : SurfacePointCut (t ≫ q)} {D : T.Modules}

include ha hl hm hw
omit [IsIntegral W]

theorem RecordsDifferences.left_degree
    (h : RecordsDifferences q A L M (i ≫ t) a b)
    (u : (Scheme.Modules.pullback t).obj L ≅ lineDual D)
    (p : CartierPoint i D X) (ho : GridOnto q (lineDual A) L M (X.i ≫ t))
    (hn : ∀ᶠ n : ℕ in atTop, diff (ranks q (lineDual A) L M n) (a + 1) b = r) :
    (actualProperCycleDegree (t ≫ q) X.cycle : ℝ) = r := by
  obtain ⟨v, hv, he, _, ⟨e⟩⟩ := terminal_ideal u p
  have hg : GridOnto q (lineDual A) L M (v ≫ i ≫ t) := by
    rw [← Category.assoc, he]
    exact ho
  have hx := h.left ha hl hm hw hg e
  rw [← Category.assoc, he] at hx
  obtain ⟨_, h₁, h₂⟩ := ((hx.degree X ha.cover.frames.dual).and hn).exists
  exact h₁.trans h₂

theorem RecordsDifferences.right_degree
    (h : RecordsDifferences q A L M (i ≫ t) a b)
    (u : (Scheme.Modules.pullback t).obj M ≅ lineDual D)
    (p : CartierPoint i D X) (ho : GridOnto q (lineDual A) L M (X.i ≫ t))
    (hn : ∀ᶠ n : ℕ in atTop, diff (ranks q (lineDual A) L M n) a (b + 1) = r) :
    (actualProperCycleDegree (t ≫ q) X.cycle : ℝ) = r := by
  obtain ⟨v, hv, he, _, ⟨e⟩⟩ := terminal_ideal u p
  have hg : GridOnto q (lineDual A) L M (v ≫ i ≫ t) := by
    rw [← Category.assoc, he]
    exact ho
  have hx := h.right ha hl hm hw hg e
  rw [← Category.assoc, he] at hx
  obtain ⟨_, h₁, h₂⟩ := ((hx.degree X ha.cover.frames.dual).and hn).exists
  exact h₁.trans h₂

end GradedSections
end WP.NefFoundations
