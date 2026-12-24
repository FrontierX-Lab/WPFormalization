import Papers.WP.Proof.External.Classical.ActualScaledSliceFromCharts

/-! A positive integral multiple of each mixed class may be selected
independently. Taking opposite powers synchronizes the two scales. -/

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

variable {J : CartierPairing A q} {C : InverseLineClasses J} {x y : A}

/-- Some positive multiple of the class admits generating affine charts.
This does not ask for a line representing the class before scaling. -/
def HasGeneratedMultiple (C : InverseLineClasses J) (x : A) : Prop :=
  ∃ (a : ℕ) (L : W.Modules), 0 < a ∧ HasGeneratedCharts q L ∧
    C.classOf L = (a : ℝ) • x

theorem HasGeneratedCharts.positive (h : HasGeneratedCharts q L)
    {n : ℕ} (hn : 0 < n) : HasGeneratedCharts q ((powerStep L n).obj (unit W)) := by
  intro u
  obtain ⟨V, hu, hv⟩ := h u
  exact ⟨V, hu, hv.positive h.cover.frames hn⟩

theorem HasGeneratedCharts.positive_class (h : HasGeneratedCharts q L)
    {a : ℕ} (ha : C.classOf L = (a : ℝ) • x) (n : ℕ) :
    C.classOf ((powerStep L n).obj (unit W)) = ((n * a : ℕ) : ℝ) • x := by
  rw [(C.power h.cover.frames (hasUnitFrames_unit W) n).2, C.trivial, add_zero,
    ha, smul_smul, Nat.cast_mul]

/-- The common multiple construction uses only the designated multiples,
so divisibility of either original class in the Picard group is unnecessary. -/
theorem HasGeneratedMultiple.synchronize (hx : HasGeneratedMultiple C x)
    (hy : HasGeneratedMultiple C y) :
    ∃ (n : ℕ) (D F : W.Modules), 0 < n ∧ HasGeneratedCharts q D ∧
      HasGeneratedCharts q F ∧ C.classOf D = (n : ℝ) • x ∧ C.classOf F = (n : ℝ) • y := by
  obtain ⟨a, D, ha, hd, hD⟩ := hx
  obtain ⟨b, F, hb, hf, hF⟩ := hy
  refine ⟨b * a, _, _, Nat.mul_pos hb ha, hd.positive hb, hf.positive ha,
    hd.positive_class hD b, ?_⟩
  rw [Nat.mul_comm b a]
  exact hf.positive_class hF a

end WP.NefFoundations
