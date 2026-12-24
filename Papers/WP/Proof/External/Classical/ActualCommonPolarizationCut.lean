import Papers.WP.Proof.External.Classical.ActualPointTopNumber

/-! A single divisor suffices to compare the two polarizations. For curves
we move it off both chart complements simultaneously. -/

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

variable {B : W.Modules} (hb : HasGeneratedCharts q B)

def TopPair (q : W ⟶ Spec (CommRingCat.of K)) (A B L M : W.Modules) (x y : ℕ) : Prop :=
  ∀ {T : Scheme.{0}} (t : T ⟶ W) [IsClosedImmersion t] [IsIntegral T],
    topologicalKrullDim T ≤ ↑(x + y : ℕ) →
      ∃ m, TopNumber q A L M t x y m ∧ TopNumber q B L M t x y m

include ha hl hm hw hb in
theorem TopPair.cut {x y : ℕ} (h : TopPair q A B L M x y)
    {X : W.Modules} (hx : HasGeneratedCharts q X)
    (t : T ⟶ W) [IsClosedImmersion t] [IsIntegral T]
    (ht : topologicalKrullDim T ≤ ↑(x + y + 1 : ℕ)) :
    ∃ (R : Scheme.{0}) (i : R ⟶ T) (m : ℕ), IsClosedImmersion i ∧
      Nonempty ((Scheme.Modules.pullback t).obj X ≅ ideal i) ∧
      GridOnto q (lineDual A) L M (i ≫ t) ∧ GridOnto q (lineDual B) L M (i ≫ t) ∧
      TopNumber q A L M (i ≫ t) x y m ∧ TopNumber q B L M (i ≫ t) x y m := by
  rcases lt_or_ge 1 (topologicalKrullDim T) with hg | hc
  · obtain ⟨R, i, ir, ci, _, e, hi⟩ :=
      IntegralSectionsAboveCurve.cut hx.integral_sections (q := q) (t := t) hg ht
    obtain ⟨m, a, b⟩ := h (i ≫ t) hi
    exact ⟨R, i, m, ci, e, grid_integral ha hl hm (i ≫ t) hw, grid_integral hb hl hm (i ≫ t) hw,
      a, b⟩
  let z := genericPoint T
  obtain ⟨U, hu, hu'⟩ := ha (t z)
  obtain ⟨V, hv, hv'⟩ := hb (t z)
  let _ : Nonempty U := ⟨⟨t z, hu⟩⟩
  let _ : Nonempty V := ⟨⟨t z, hv⟩⟩
  have f := hx.cover.pullback t
  obtain ⟨R, i, ci, ⟨e⟩, _, hs⟩ := exists_moving_divisor_in_chart (q := t ≫ q)
    f.frames f.generated (𝟙 T) hc (t ⁻¹ᵁ U ⊓ t ⁻¹ᵁ V) z ⟨hu, hv⟩
  have hr : topologicalKrullDim R ≤ 0 := by
    simpa using cartier_dimension_drop i (f.frames.ideal_equations e) (n := 0) (by simpa using hc)
  let C : SurfacePointCut q :=
    ⟨R, i ≫ t, inferInstance, actualProperZeroDimensional_isFinite _ hr⟩
  have hp : Set.range C.i ⊆ (U : Set W) ∩ (V : Set W) := by
    rintro _ ⟨w, rfl⟩
    exact hs ⟨⟨i w, rfl⟩, ⟨w, rfl⟩⟩
  exact ⟨R, i, _, ci, ⟨e⟩, grid_terminal ha hl hm C hu' (fun _ h => (hp h).1),
    grid_terminal hb hl hm C hv' (fun _ h => (hp h).2),
    top_point ha.cover.frames hl.cover.frames hm.cover.frames C x y,
    top_point hb.cover.frames hl.cover.frames hm.cover.frames C x y⟩


end GradedSections
end WP.NefFoundations
