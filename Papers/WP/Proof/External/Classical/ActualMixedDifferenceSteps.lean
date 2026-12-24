import Papers.WP.Proof.External.Classical.ActualMixedRelativeDifference

/-! Every fixed mixed difference moves through an integral cut or a finite
cut in one chart, with no vanishing hypotheses on any cohomology group. -/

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

variable {L M A : W.Modules} {d : ℕ} {R : Scheme.{0}}
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (ha : HasGeneratedCharts q A) (hl : HasGeneratedCharts q L) (hm : HasGeneratedCharts q M)

include ha hl hm

theorem grid_integral (t : T ⟶ W) [IsIntegral T] [IsClosedImmersion t]
    (hw : topologicalKrullDim W ≤ ↑d) : GridOnto q (lineDual A) L M t :=
  integral_grid_onto t ha.cover.frames.dual (generated_double_dual ha) hl hm
    (t.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le.trans hw)

theorem grid_terminal (C : SurfacePointCut q) [Nonempty U] (hu : GeneratedInverseChart q A U)
    (hc : Set.range C.i ⊆ (U : Set W)) : GridOnto q (lineDual A) L M C.i := by
  obtain ⟨O, ho, _, ⟨u⟩⟩ := ha.cover.frames.affine_cover
  let e := (lineDoubleDualIso A O u ho).symm
  have hg := hu.precompose e.hom ((SheafOfModules.overFunctor W.ringCatSheaf U).mapIso e) rfl
  exact point_grid_onto ha.cover.frames.dual hl hm C hg hc

variable {t : T ⟶ W} [IsIntegral T] [IsClosedImmersion t]
    {i : R ⟶ T} [IsClosedImmersion i] (hw : topologicalKrullDim W ≤ ↑d)
    (h : GridOnto q (lineDual A) L M (i ≫ t))

include hw
omit [IsIntegral W]

theorem grid_finite (b c n : ℕ) :
    FiniteSection q (lineDual A) n ((grid L M b c).obj (directUnit t)) :=
  finite_section_grid t ha.cover.frames.dual hl.cover hm.cover
    (finite_twist_integral ha
      (t.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le.trans hw) n) b c

include h

theorem grid_left (e : (Scheme.Modules.pullback t).obj L ≅ ideal i) (x y : ℕ) :
    ∀ᶠ n : ℕ in atTop, diff (flagRanks q (lineDual A) L M (i ≫ t) n) x y =
      diff (flagRanks q (lineDual A) L M t n) (x + 1) y := by
  have he : ∀ᶠ n : ℕ in atTop, diff (flagRanks q (lineDual A) L M (i ≫ t) n) x y =
      diff (stepX (flagRanks q (lineDual A) L M t n)) x y := by
    apply diff_eventually (g := fun n => stepX (flagRanks q (lineDual A) L M t n))
    intro b c _
    let u := (grid L M b c).mapIso (ideal_step hl.cover.frames e).some ≪≫
      (grid_stepX L M (directUnit t) b c).some
    filter_upwards [grid_onto_cut t i ha.cover.frames.dual hl.cover.frames hm.cover.frames h b c
      (grid_finite ha hl hm hw b c)] with n hn
    rw [hilbert_iso q (lineDual A) u] at hn
    exact hn
  exact he.mono fun n hn => hn.trans (diff_stepX _ x y)

theorem grid_right (e : (Scheme.Modules.pullback t).obj M ≅ ideal i) (x y : ℕ) :
    ∀ᶠ n : ℕ in atTop, diff (flagRanks q (lineDual A) L M (i ≫ t) n) x y =
      diff (flagRanks q (lineDual A) L M t n) x (y + 1) := by
  have he : ∀ᶠ n : ℕ in atTop, diff (flagRanks q (lineDual A) L M (i ≫ t) n) x y =
      diff (stepY (flagRanks q (lineDual A) L M t n)) x y := by
    apply diff_eventually (g := fun n => stepY (flagRanks q (lineDual A) L M t n))
    intro b c _
    let u := (grid L M b c).mapIso (ideal_step hm.cover.frames e).some
    filter_upwards [grid_onto_cut t i ha.cover.frames.dual hl.cover.frames hm.cover.frames h b c
      (grid_finite ha hl hm hw b c)] with n hn
    rw [hilbert_iso q (lineDual A) u] at hn
    exact hn
  exact he.mono fun n hn => hn.trans (diff_stepY _ x y)

end GradedSections
end WP.NefFoundations
