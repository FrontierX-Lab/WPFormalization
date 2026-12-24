import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalCharacter

/-! Word induction for lifts of two peripheral generators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel.Axial.Classification

variable {T : Type} [Group T] {A B C D : SL(2, ℝ)}

local notation "φ" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)

theorem propagated {a b : T} (h : Subgroup.closure ({a, b} : Set T) = ⊤)
    (ρ σ : T →* PSL2)
    (hA : φ A = ρ a) (hB : φ B = ρ b)
    (hC : φ C = σ a) (hD : φ D = σ b)
    (ha : tau A = tau C) (hb : tau B = tau D) (hab : tau (A * B) = tau (C * D))
    (t : T) :
    ∃ X Y : SL(2, ℝ), φ X = ρ t ∧ φ Y = σ t ∧ tau X = tau Y := by
  have ht : t ∈ Subgroup.closure ({a, b} : Set T) := by rw [h]; exact Subgroup.mem_top _
  suffices ∃ X Y : SL(2, ℝ), φ X = ρ t ∧ φ Y = σ t ∧ synchronized A B C D X Y by
    obtain ⟨X, Y, hx, hy, hh⟩ := this
    exact ⟨X, Y, hx, hy, hh.1⟩
  induction ht using Subgroup.closure_induction_right with
  | one =>
    refine ⟨1, 1, by rw [map_one, map_one], by rw [map_one, map_one], ?_⟩
    simp only [synchronized, one_mul, ha, hb, hab, and_self]
  | mul_right t _ u hu ih =>
    obtain ⟨X, Y, hx, hy, hh⟩ := ih
    rcases hu with rfl|rfl
    · exact ⟨X * A, Y * C, by rw [map_mul, map_mul, hx, hA], by rw [map_mul, map_mul, hy, hC],
        hh.left ha⟩
    exact ⟨X * B, Y * D, by rw [map_mul, map_mul, hx, hB], by rw [map_mul, map_mul, hy, hD],
      hh.right ha hb hab⟩
  | mul_inv_cancel t _ u hu ih =>
    obtain ⟨X, Y, hx, hy, hh⟩ := ih
    rcases hu with rfl|rfl
    · exact ⟨X * A⁻¹, Y * C⁻¹, by rw [map_mul, map_mul, map_inv, map_inv, hx, hA],
        by rw [map_mul, map_mul, map_inv, map_inv, hy, hC], hh.inverse ha (hh.left ha)⟩
    exact ⟨X * B⁻¹, Y * D⁻¹, by rw [map_mul, map_mul, map_inv, map_inv, hx, hB],
      by rw [map_mul, map_mul, map_inv, map_inv, hy, hD], hh.inverse hb (hh.right ha hb hab)⟩

end WP.Geometry.HyperbolicGaps.Normal
