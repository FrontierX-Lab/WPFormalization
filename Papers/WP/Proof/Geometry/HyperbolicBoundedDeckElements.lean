import Papers.WP.Proof.Geometry.HyperbolicDisjointRepresentatives

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FreeLoops

/-- Proper discontinuity of the actual discrete SL action makes the set of
actual deck elements with bounded displacement at a fixed point finite.
No quotient compactness, finite area, or freeness is required. -/
theorem finite_bounded_deck_displacement (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (z : ℍ) (R : ℝ) : Set.Finite {γ : Γ | dist z ((γ : SL(2, ℝ)) • z) ≤ R} := by
  have h := finite_disjoint_inter_image (Γ := Γ) (K := {z}) (L := closedBall z R)
    isCompact_singleton (isCompact_closedBall z R)
  apply h.subset
  intro γ hγ
  refine ⟨(γ : SL(2, ℝ)) • z, ⟨z, by simp, rfl⟩, ?_⟩
  change dist z ((γ : SL(2, ℝ)) • z) ≤ R at hγ
  simpa only [mem_closedBall, dist_comm] using hγ

/-- Original non-proper-power primitivity is preserved by actual group
conjugation; the proof is purely the group identity for conjugate powers. -/
theorem primitive_of_conjugate {G : Type*} [Group G] (b γ : G)
    (hp : ∀ a : G, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ γ) :
    ∀ a : G, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ b * γ * b⁻¹ := by
  intro a m hm he
  apply hp (b⁻¹ * a * b) m hm
  calc
    _ = b⁻¹ * a ^ m * b := by
      simpa only [inv_inv] using (conj_pow (i := m) (a := b⁻¹) (b := a))
    _ = γ := by rw [he]; group

end WP.Geometry.HyperbolicModel.FreeLoops
