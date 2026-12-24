import Papers.WP.Proof.External.Classical.ActualGeneratedTensor

/-! Integer mixtures of two opposite generated rays. The two rays are
first put on a common scale. -/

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
variable {m s t : ℕ}

theorem ray_swap (n s : ℕ) :
    Nonempty (ray M L n s ≅ (grid L M s (s * n)).obj (unit W)) := by
  unfold ray pencilInverseLine
  rw [Nat.mul_one]
  exact powers_comm M L (unit W) (s * n) s

include hl hm in
theorem generated_opposite [IsSeparated q] (h : HasGeneratedCharts q (ray L M m s))
    (g : HasGeneratedCharts q (ray M L n t)) (hs : 0 < s) (ht : 0 < t)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    HasGeneratedCharts q (pencilInverseLine L M (m * a + b) (a + n * b) (s * t)) := by
  have h₁ := ray_multiple hl hm (ray_multiple hl hm h ht) ha
  have h₂ := ray_multiple hm hl (ray_multiple hm hl g hs) hb
  rw [Nat.mul_comm t s] at h₂
  let F := (grid L M (s * t * b) (s * t * b * n)).obj (unit W)
  have hf : HasGeneratedCharts q F := generated_iso h₂
    (ray_swap (L := L) (M := M) n (s * t * b)).some.symm
  have h₃ := generated_tensor h₁ hf
  let e := (frame_grid hl hm hf.cover.frames (s * t * a * m) (s * t * a * 1)).some
  let f := (grid_combine L M (unit W) (s * t * a * m) (s * t * a * 1)
    (s * t * b) (s * t * b * n)).some
  apply generated_iso h₃
  change (grid L M (s * t * (m * a + b)) (s * t * (a + n * b))).obj (unit W) ≅ _
  rw [show s * t * (m * a + b) = s * t * a * m + s * t * b by ring,
    show s * t * (a + n * b) = s * t * a * 1 + s * t * b * n by ring]
  exact f.symm ≪≫ e.symm


end GradedSections
end WP.NefFoundations
