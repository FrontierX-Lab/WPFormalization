import Papers.WP.Proof.External.Classical.ActualShiftedGridDifferences

/-! On a finite scheme any positive-order difference vanishes. Order zero
recovers the actual length of the scheme, independent of the polarization. -/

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

def TopNumber (q : W ⟶ Spec (CommRingCat.of K)) (A L M : W.Modules)
    (t : T ⟶ W) (x y m : ℕ) : Prop :=
  ∀ p r, ∀ᶠ n : ℕ in atTop,
    diff (translateGrid p r (flagRanks q (lineDual A) L M t n)) x y = m

theorem diff_constant (m : ℝ) (x y : ℕ) :
    diff (fun _ _ => m) x y = if x + y = 0 then m else 0 := by
  have hx : stepX (fun _ _ => m) = 0 := by funext i j; simp [stepX]
  have hy : stepY (fun _ _ => m) = 0 := by funext i j; simp [stepY]
  cases y with
  | succ y => simp [← diff_stepY, hy, diff_zero]
  | zero =>
    cases x with
    | zero => rfl
    | succ x => simp [← diff_stepX, hx, diff_zero]

theorem top_point {L M A : W.Modules} (ha : HasUnitFrames A)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (C : SurfacePointCut q) (x y : ℕ) :
    TopNumber q A L M C.i x y (if x + y = 0 then (C.i ≫ q).finrank default else 0) := by
  let _ := C.closed
  let _ := C.finite
  intro p r
  refine Eventually.of_forall fun n => ?_
  have h : translateGrid p r (flagRanks q (lineDual A) L M C.i n) =
      fun _ _ => ((C.i ≫ q).finrank default : ℝ) := by
    funext b c
    let e := (point_grid_iso C hl hm (p + b) (r + c)).some
    exact (congrFun (hilbert_iso q (lineDual A) e) n).trans (hilbert_point q ha.dual C.i n)
  rw [h, diff_constant]
  split <;> simp


end GradedSections
end WP.NefFoundations
