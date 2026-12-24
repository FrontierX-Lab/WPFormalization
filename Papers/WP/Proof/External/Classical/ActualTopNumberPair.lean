import Papers.WP.Proof.External.Classical.ActualCommonPolarizationCut

/-! The leading difference of the rank has a nonnegative integral value,
independent of both the starting twist and the polarization. -/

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

include ha hl hm hw hb

theorem TopPair.left {x y : ℕ} (h : TopPair q A B L M x y) :
    TopPair q A B L M (x + 1) y := by
  intro T t ct it ht
  rw [show x + 1 + y = x + y + 1 by omega] at ht
  obtain ⟨R, i, m, ci, ⟨e⟩, u, v, a, b⟩ := TopPair.cut ha hl hm hw hb h hl t ht
  refine ⟨m, ?_, ?_⟩
  · intro p r
    filter_upwards [a p r, shifted_left ha hl hm hw u e p r x y] with n hn he
    exact he.symm.trans hn
  · intro p r
    filter_upwards [b p r, shifted_left hb hl hm hw v e p r x y] with n hn he
    exact he.symm.trans hn

theorem TopPair.right {x y : ℕ} (h : TopPair q A B L M x y) :
    TopPair q A B L M x (y + 1) := by
  intro T t ct it ht
  rw [← Nat.add_assoc] at ht
  obtain ⟨R, i, m, ci, ⟨e⟩, u, v, a, b⟩ := TopPair.cut ha hl hm hw hb h hm t ht
  refine ⟨m, ?_, ?_⟩
  · intro p r
    filter_upwards [a p r, shifted_right ha hl hm hw u e p r x y] with n hn he
    exact he.symm.trans hn
  · intro p r
    filter_upwards [b p r, shifted_right hb hl hm hw v e p r x y] with n hn he
    exact he.symm.trans hn

theorem top_pair (x y : ℕ) : TopPair q A B L M x y := by
  induction x with
  | succ x ih => exact TopPair.left ha hl hm hw hb ih
  | zero =>
    induction y with
    | succ y ih => exact TopPair.right ha hl hm hw hb ih
    | zero =>
      intro T t ct it ht
      have h : topologicalKrullDim T ≤ 0 := by simpa using ht
      let C : SurfacePointCut q :=
        ⟨T, t, ct, actualProperZeroDimensional_isFinite _ h⟩
      exact ⟨_, top_point ha.cover.frames hl.cover.frames hm.cover.frames C 0 0,
        top_point hb.cover.frames hl.cover.frames hm.cover.frames C 0 0⟩


end GradedSections
end WP.NefFoundations
