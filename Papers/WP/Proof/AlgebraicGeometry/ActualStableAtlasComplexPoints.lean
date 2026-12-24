import Mathlib.Analysis.Complex.Polynomial.Basic
import Papers.WP.Proof.AlgebraicGeometry.ActualStableAtlasFiniteTypeTest

/-! A test for joint surjectivity using only the complex curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

open WP.Geometry.Prestable

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g n : ℕ} {ι : Type} {T S : Scheme.{0}} (Y : ι → M g n)
    (q : T ⟶ U) (G : StableMarkedCurveFamily T g n)

/-- Each individual complex curve is related to a chart by an actual
marked comparison with nonempty base. No universal property is required. -/
def CoversComplexCurves : Prop :=
  ∀ D : StableMarkedCurveFamily U g n, ∃ (i : ι) (P : Scheme.{0}),
    Nonempty (MarkedChartSpan (𝟙 U) (Y i).ground D (Y i).family P) ∧ Nonempty ↥P

variable {Y q G}

theorem CoversComplexCurves.contains [LocallyOfFiniteType q]
    (h : CoversComplexCurves Y) (P : ι → Scheme.{0})
    (C : ∀ i, MarkedChartSpan q (Y i).ground G (Y i).family (P i))
    (hc : ∀ i, (C i).Universal) (x : T) (hx : IsClosed ({x} : Set T)) :
    ∃ (i : ι) (z : P i), (C i).left z = x := by
  let y := pointOfClosedPoint q x hx
  have hy : y ≫ q = 𝟙 _ := pointOfClosedPoint_comp q x hx
  obtain ⟨i, W, hB, ⟨w⟩⟩ := h (cartesianStableFamily G y)
  rw [← hy] at hB
  obtain ⟨B⟩ := hB
  let Z : MarkedChartSpan q (Y i).ground G (Y i).family W :=
    { curve := B.curve
      projection := B.projection
      left := B.left ≫ y
      right := B.right
      comm := (Category.assoc _ _ _).trans B.comm
      toLeft := B.toLeft ≫ pullback.fst G.prestable.projection y
      toRight := B.toRight
      leftCart := B.leftCart.paste_horiz (IsPullback.of_hasPullback G.prestable.projection y)
      rightCart := B.rightCart
      marks := B.marks
      section_eq := B.section_eq
      leftMarks := fun j => by
        rw [← Category.assoc, B.leftMarks, Category.assoc, Category.assoc]
        exact congrArg (B.left ≫ ·) (cartesianMarks_fst G.prestable.projection y
          G.prestable.marks G.prestable.section_eq j)
      rightMarks := B.rightMarks }
  obtain ⟨u, hu, _⟩ := hc i Z
  refine ⟨i, u w, ?_⟩
  rw [← Scheme.Hom.comp_apply, hu.1]
  exact pointOfClosedPoint_apply q x hx (B.left w)

/-- Joint surjectivity for a locally finite type test follows by removing the
union of the open images and looking for a closed point in its complement. -/
theorem CoversComplexCurves.surjective [LocallyOfFiniteType q]
    (h : CoversComplexCurves Y) (P : ι → Scheme.{0})
    (C : ∀ i, MarkedChartSpan q (Y i).ground G (Y i).family (P i))
    (hc : ∀ i, (C i).Universal) (he : ∀ i, Etale (C i).left)
    (x : T) : ∃ (i : ι) (z : P i), (C i).left z = x := by
  let _ : JacobsonSpace ↥T := LocallyOfFiniteType.jacobsonSpace q
  let V := ⋃ i, Set.range (C i).left
  have ho : IsOpen V := isOpen_iUnion fun i => (C i).left.isOpenMap.isOpen_range
  suffices x ∈ V from Set.mem_iUnion.mp this
  by_contra ha
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints
    (show Vᶜ.Nonempty from ⟨x, ha⟩) ho.isClosed_compl.isLocallyClosed
  exact hz (Set.mem_iUnion.mpr (h.contains P C hc z hzc))

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
