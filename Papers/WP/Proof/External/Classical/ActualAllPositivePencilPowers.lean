import Papers.WP.Proof.External.Classical.ActualGeneratedOppositeRays

/-! Arbitrary positive rational slopes have a generated integral multiple
once each boundary is approached by generated interior rays. -/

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

theorem pencil_coordinates {m n a b z i j : ℕ}
    (ha : a + j = n * i) (hb : b + i = m * j) (hz : z + 1 = m * n) :
    m * a + b = z * i ∧ a + n * b = z * j := by
  constructor
  · suffices h : m * a + b + i = z * i + i from Nat.add_right_cancel h
    calc
      m * a + b + i = m * (a + j) := by rw [Nat.add_assoc, hb, Nat.mul_add]
      _ = (z + 1) * i := by rw [ha, hz, Nat.mul_assoc]
      _ = z * i + i := by ring
  · suffices h : a + n * b + j = z * j + j from Nat.add_right_cancel h
    calc
      a + n * b + j = n * (b + i) := by
        rw [Nat.add_right_comm, ha, Nat.mul_add, Nat.add_comm]
      _ = (z + 1) * j := by rw [hb, hz, ← Nat.mul_assoc, Nat.mul_comm n m]
      _ = z * j + j := by ring

include hl hm in
theorem all_positive_powers [IsSeparated q] (g : CofinalGeneration q L M)
    (f : CofinalGeneration q M L) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    ∃ s : ℕ, 0 < s ∧ HasGeneratedCharts q (pencilInverseLine L M i j s) := by
  obtain ⟨m, s, hm', hs, h₁⟩ := g (i + 1)
  obtain ⟨n, t, hn', ht, h₂⟩ := f (j + 1)
  have h₃ : j < n * i := hn'.trans (Nat.le_mul_of_pos_right n hi)
  have h₄ : i < m * j := hm'.trans (Nat.le_mul_of_pos_right m hj)
  have h₅ : 1 < m * n := (show 1 < m by omega).trans_le (Nat.le_mul_of_pos_right m (by omega))
  have hh := generated_opposite hl hm h₁ h₂ hs ht (Nat.sub_pos_of_lt h₃) (Nat.sub_pos_of_lt h₄)
  obtain ⟨r, e⟩ := pencil_coordinates (Nat.sub_add_cancel h₃.le) (Nat.sub_add_cancel h₄.le)
    (Nat.sub_add_cancel h₅.le)
  rw [r, e] at hh
  refine ⟨s * t * (m * n - 1), Nat.mul_pos (Nat.mul_pos hs ht) (Nat.sub_pos_of_lt h₅), ?_⟩
  unfold pencilInverseLine at hh ⊢
  rw [← Nat.mul_assoc _ _ i, ← Nat.mul_assoc _ _ j] at hh
  exact hh


end GradedSections
end WP.NefFoundations
