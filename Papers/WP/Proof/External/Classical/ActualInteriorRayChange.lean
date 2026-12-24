import Papers.WP.Proof.External.Classical.ActualCofinalRankVolumes

/-! Replace the second axis by an interior line. The positive ray
indexed by u is recovered at index n*u-1 in the new coordinates. -/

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

variable {B : Type} [CommRing B] [Algebra ℝ B] {I : B →ₗ[ℝ] ℝ} {x y : B}
    {L M : W.Modules} {u k d n : ℕ} {a : ℝ}
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)

def reindex (n u : ℕ) := n * u - 1

theorem reindex_succ (hn : 0 < n) (hu : 0 < u) : reindex n u + 1 = n * u :=
  Nat.sub_add_cancel (Nat.mul_pos hn hu)

theorem reindex_ge (hn : 0 < n) (u : ℕ) : u ≤ reindex n (u + 1) := by
  have h := Nat.le_mul_of_pos_left (u + 1) hn
  unfold reindex
  omega

include hl hm

theorem ray_power_iso (u k : ℕ) :
    Nonempty ((powerStep (ray L M u 1) k).obj (unit W) ≅ ray L M u k) := by
  let e := (ray_grid hl hm u 1 k 0).some
  change Nonempty ((powerStep (ray L M u 1) k).obj (unit W) ≅
    (grid L M (k * u) (k * 1)).obj (unit W))
  rw [show k * u = 1 * k * u by ring, show k * 1 = 1 * k + 1 * 0 by ring]
  exact ⟨e⟩

theorem interior_iso (hn : 0 < n) (hu : 0 < u) (k : ℕ) :
    Nonempty (ray L (ray M L n 1) (reindex n u) k ≅ ray L M u (k * n)) := by
  let e := (ray_power_iso hm hl n (k * 1)).some
  let f := (powers_comm M L (unit W) (k * 1 * n) (k * 1 * 1)).some
  let g := (powerStep L (k * reindex n u)).mapIso (e ≪≫ f)
  have h₁ : k * reindex n u + k * 1 * 1 = k * n * u := by
    rw [Nat.mul_one, Nat.mul_one, ← Nat.mul_succ, Nat.succ_eq_add_one,
      reindex_succ hn hu, Nat.mul_assoc]
  have h₂ : k * 1 * n = k * n * 1 := by ring
  refine ⟨g ≪≫ ?_⟩
  rw [power_combine, h₁, h₂]
  exact Iso.refl _


end GradedSections
end WP.NefFoundations
