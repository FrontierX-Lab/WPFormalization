import Papers.WP.Proof.External.Classical.ActualInteriorRayChange

/-! Transfer of generation and of section counts to an interior axis. -/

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

def CofinalGeneration (q : W ⟶ Spec (CommRingCat.of K)) (L M : W.Modules) : Prop :=
  ∀ N : ℕ, ∃ m s : ℕ, N ≤ m ∧ 0 < s ∧ HasGeneratedCharts q (ray L M m s)

include hl hm

theorem interior_power (hk : 0 < k) (hg : HasGeneratedCharts q (ray M L n k)) :
    GeneratedPower q (ray M L n 1) :=
  ⟨k, hk, generated_iso hg (ray_power_iso hm hl n k).some⟩

theorem interior_generated (hn : 0 < n) (hu : 0 < u)
    (hg : HasGeneratedCharts q (ray L M u k)) :
    HasGeneratedCharts q (ray L (ray M L n 1) (reindex n u) k) :=
  generated_iso (ray_multiple hl hm hg hn) (interior_iso hl hm hn hu k).some

theorem CofinalGeneration.interior (h : CofinalGeneration q L M) (hn : 0 < n) :
    CofinalGeneration q L (ray M L n 1) := by
  intro N
  obtain ⟨m, s, hm', hs, hg⟩ := h (N + 1)
  have h₁ : 0 < m := by omega
  have h₂ := Nat.le_mul_of_pos_left m hn
  exact ⟨_, s, by unfold reindex; omega, hs, interior_generated hl hm hn h₁ hg⟩

theorem interior_sections (hn : 0 < n) (hu : 0 < u) (j : ℕ) :
    sections q (ray L (ray M L n 1) (reindex n u) 1) j = sections q (ray L M u n) j := by
  apply sections_of_power_iso q (hl.pencil (hm.pencil hl n 1 1) (reindex n u) 1 1)
    (hl.pencil hm u 1 n)
  let e := (ray_power_iso hl (hm.pencil hl n 1 1) (reindex n u) j).some
  let f := (interior_iso hl hm hn hu j).some
  let g := (frame_power_grid hl hm (hasUnitFrames_unit W) (n * u) (n * 1) j).some
  refine e ≪≫ f ≪≫ ?_ ≪≫ g.symm
  change (grid L M (j * n * u) (j * n * 1)).obj (unit W) ≅ _
  rw [show j * n * u = n * u * j by ring, show j * n * 1 = n * 1 * j by ring]


end GradedSections
end WP.NefFoundations
