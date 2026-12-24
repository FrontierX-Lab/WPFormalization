import Papers.WP.Proof.Geometry.EndpointAxisDistance
import Papers.WP.Proof.Geometry.HyperbolicPositiveLength

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Metric

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial

/-- A general metric consequence of pointwise separation. Neither closedness
of the two sets nor attainment of distance to a set is required. -/
theorem disjoint_infDist_tubes_of_separation {X : Type*} [PseudoMetricSpace X]
    (A B : Set X) (hA : A.Nonempty) (hB : B.Nonempty) (r s : ℝ)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, r + s ≤ dist x y) :
    Disjoint {z | infDist z A < r} {z | infDist z B < s} := by
  rw [Set.disjoint_left]
  intro z hzA hzB
  obtain ⟨x, hx, hzx⟩ := (Metric.infDist_lt_iff hA).mp hzA
  obtain ⟨y, hy, hzy⟩ := (Metric.infDist_lt_iff hB).mp hzB
  have hxy := hsep x hx y hy
  have htri := dist_triangle x z y
  rw [dist_comm x z] at htri
  linarith

/-- Canonical open collars of the two actual normalized geodesics are
disjoint. All group-theoretic input is derived from freeness of the actual
SL₂ action. The two geometric nonintersection inputs remain explicit until
the global simple-axis normalization is assembled. -/
theorem normalized_standard_tubes_disjoint (Γ : Subgroup SL(2, ℝ))
    [IsCancelSMul Γ ℍ] (x y a b : ℝ)
    (hx : 0 < x) (hxy : x < y) (ha : 0 < a) (hb : 0 < b)
    (hA : diagonal a ∈ Γ) (hB : endpointTranslation x y hxy b ∈ Γ)
    (h₁ : Disjoint (range (conjugateAxis (endpointFrame x y hxy)))
      (range (conjugateAxis (diagonal a * endpointFrame x y hxy))))
    (h₂ : Disjoint (range axis)
      (range (conjugateAxis (endpointTranslation x y hxy b)))) :
    Disjoint {z : ℍ | infDist z (range axis) < Real.arsinh (1 / Real.sinh (a / 2))}
      {z : ℍ | infDist z (range (conjugateAxis (endpointFrame x y hxy))) <
        Real.arsinh (1 / Real.sinh (b / 2))} := by
  have ht : 2 ≤ |Matrix.trace (diagonal a * (endpointTranslation x y hxy b)⁻¹).val| :=
    HyperbolicModel.FreeLoops.abs_trace_ge_two Γ
      ⟨_, Γ.mul_mem hA (Γ.inv_mem hB)⟩
  apply disjoint_infDist_tubes_of_separation _ _ (range_nonempty _) (range_nonempty _)
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  exact standard_width_sum_le_axis_distance x y a b hx hxy ha hb h₁ h₂ ht s t

end WP.Geometry.HyperbolicCollar
