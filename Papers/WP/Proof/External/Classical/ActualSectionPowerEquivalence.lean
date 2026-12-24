import Papers.WP.Proof.External.Classical.ActualGeometricPureVolume

/-! Comparison of the positive global ranks uses cancellation of equal
inverse powers. This avoids choosing any compatible dual frame systems. -/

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

variable {L M : W.Modules} (q : W ⟶ Spec (CommRingCat.of K))
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)

include hl hm

theorem sections_of_power_iso {a b : ℕ}
    (u : (powerStep L a).obj (unit W) ≅ (powerStep M b).obj (unit W)) :
    sections q L a = sections q M b := by
  let P := powerStep (lineDual L) a
  let Q := powerStep (lineDual M) b
  let e := P.mapIso ((dual_cancel hm (unit W) b).some.symm ≪≫ Q.mapIso u.symm) ≪≫
    (powers_comm (lineDual L) (lineDual M) ((powerStep L a).obj (unit W)) a b).some ≪≫
    Q.mapIso (dual_cancel hl (unit W) a).some
  exact congrArg (Nat.cast : ℕ → ℝ) (globalIso q e).finrank_eq

theorem sections_ray (u k n : ℕ) :
    sections q (ray L M u k) n = sections q (ray L M u 1) (n * k) := by
  apply sections_of_power_iso q (hl.pencil hm u 1 k) (hl.pencil hm u 1 1)
  let a := (ray_grid hl hm u k n 0).some
  let b := (ray_grid hl hm u 1 (n * k) 0).some
  have h : (grid L M (k * n * u) (k * n + k * 0)).obj (unit W) =
      (grid L M (1 * (n * k) * u) (1 * (n * k) + 1 * 0)).obj (unit W) := by
    rw [Nat.one_mul, Nat.mul_zero, Nat.mul_zero, Nat.mul_comm k n]
  exact a ≪≫ eqToIso h ≪≫ b.symm


end GradedSections
end WP.NefFoundations
