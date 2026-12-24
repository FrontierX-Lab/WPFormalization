import Papers.WP.Proof.Geometry.Node.ProjectiveLineOverlapUnit
import Papers.WP.Proof.Geometry.Node.TwoOpenUnitModuleSheaf

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite

namespace WP.Geometry.ProjectiveLineSheaf
open TwoOpenLineSheaf

variable (K : Type) [CommRing K]

/-- The positive coordinate-gluing model on the SAME original Proj P¹.
Its direction is certified below by the actual tautological frames and homogeneous sections. -/
abbrev positiveO1 : (line K).Modules :=
  lineSheaf (line K) (U K 0) (U K 1) (overlapUnit K)

theorem positiveO1_locallyFree : (positiveO1 K).IsLocallyFree :=
  lineSheaf_locallyFree (line K) (U K 0) (U K 1) (overlapUnit K) (U_cover K)

/-- The true global homogeneous coordinate X₀, with coefficients (1,X₀/X₁). -/
def coordinate0 : Γ(positiveO1 K, ⊤) :=
  ⟨(1, res (line K) inf_le_right (coordinateSection K 1 0)), by
    change res (line K) _ (res (line K) _ (coordinateSection K 1 0)) =
      localUnit (line K) (U K 0) (U K 1) (overlapUnit K) ⊤ * res (line K) _ 1
    simp only [map_one, mul_one, localUnit, overlapUnit, res_res]
    change res (line K) _ (coordinateSection K 1 0) =
      res (line K) _ (res (line K) _ (coordinateSection K 1 0))
    simp only [res_res]⟩

/-- The true global homogeneous coordinate X₁, with coefficients (X₁/X₀,1). -/
def coordinate1 : Γ(positiveO1 K, ⊤) :=
  ⟨(res (line K) inf_le_right (coordinateSection K 0 1), 1), by
    change res (line K) _ 1 =
      localUnit (line K) (U K 0) (U K 1) (overlapUnit K) ⊤ *
        res (line K) _ (res (line K) _ (coordinateSection K 0 1))
    simp only [map_one]
    change 1 = res (line K) (inf_le_right : ⊤ ⊓ overlap K ≤ overlap K) (u K) *
      res (line K) _ (res (line K) _ (coordinateSection K 0 1))
    have h := congrArg (res (line K) (show ⊤ ⊓ overlap K ≤ overlap K from inf_le_right))
      (u_mul_v K)
    simp only [map_mul, map_one] at h
    change res (line K) _ (u K) *
      res (line K) _ (res (line K) _ (coordinateSection K 0 1)) = 1 at h
    simp only [res_res] at h ⊢
    exact h.symm⟩

theorem coordinate0_first (W : (line K).Opens) (hW : W ≤ U K 0) :
    localLeft (line K) (U K 0) (U K 1) (overlapUnit K) W hW
      (restrict (line K) (U K 0) (U K 1) (overlapUnit K) le_top (coordinate0 K)) = 1 := by
  change res (line K) _ (res (line K) _ 1) = 1
  simp only [map_one]

theorem coordinate1_second (W : (line K).Opens) (hW : W ≤ U K 1) :
    localRight (line K) (U K 0) (U K 1) (overlapUnit K) W hW
      (restrict (line K) (U K 0) (U K 1) (overlapUnit K) le_top (coordinate1 K)) = 1 := by
  change res (line K) _ (res (line K) _ 1) = 1
  simp only [map_one]

/-- The original coordinate X₀ actually generates the sheaf on the original D(X₀). -/
theorem coordinate0_generates (W : (line K).Opens) (hW : W ≤ U K 0)
    (a : Γ(positiveO1 K, W)) :
    ∃ r : Γ(line K, W), a = r •
      restrict (line K) (U K 0) (U K 1) (overlapUnit K) le_top (coordinate0 K) := by
  let e := localLeft (line K) (U K 0) (U K 1) (overlapUnit K) W hW
  refine ⟨e a, e.injective ?_⟩
  erw [e.map_smul]
  rw [coordinate0_first K W hW, smul_eq_mul, mul_one]

/-- The original coordinate X₁ actually generates the sheaf on the original D(X₁). -/
theorem coordinate1_generates (W : (line K).Opens) (hW : W ≤ U K 1)
    (a : Γ(positiveO1 K, W)) :
    ∃ r : Γ(line K, W), a = r •
      restrict (line K) (U K 0) (U K 1) (overlapUnit K) le_top (coordinate1 K) := by
  let e := localRight (line K) (U K 0) (U K 1) (overlapUnit K) W hW
  refine ⟨e a, e.injective ?_⟩
  erw [e.map_smul]
  rw [coordinate1_second K W hW, smul_eq_mul, mul_one]

/-- The original tautological local frame (1,X₁/X₀), restricted to the true overlap. -/
def tautologicalFrame0 : Γ(line K, overlap K) × Γ(line K, overlap K) := (1, v K)

/-- The other original tautological local frame (X₀/X₁,1), on that SAME overlap. -/
def tautologicalFrame1 : Γ(line K, overlap K) × Γ(line K, overlap K) := (u K, 1)

theorem tautological_frame_transition : tautologicalFrame1 K = u K • tautologicalFrame0 K := by
  apply Prod.ext
  · change u K = u K * 1
    exact (mul_one _).symm
  · change 1 = u K * v K
    exact (u_mul_v K).symm

/-- Actual dual evaluation on those frames has exactly the positive O(1) matching direction. -/
theorem dual_tautological_transition
    (ell : (Γ(line K, overlap K) × Γ(line K, overlap K)) →ₗ[Γ(line K, overlap K)]
      Γ(line K, overlap K)) :
    ell (tautologicalFrame1 K) = u K * ell (tautologicalFrame0 K) := by
  rw [tautological_frame_transition, map_smul, smul_eq_mul]

theorem coordinate0_dual_values :
    (LinearMap.fst Γ(line K, overlap K) Γ(line K, overlap K) Γ(line K, overlap K)
        (tautologicalFrame0 K),
      LinearMap.fst Γ(line K, overlap K) Γ(line K, overlap K) Γ(line K, overlap K)
        (tautologicalFrame1 K)) = (1, u K) := rfl

theorem coordinate1_dual_values :
    (LinearMap.snd Γ(line K, overlap K) Γ(line K, overlap K) Γ(line K, overlap K)
        (tautologicalFrame0 K),
      LinearMap.snd Γ(line K, overlap K) Γ(line K, overlap K) Γ(line K, overlap K)
        (tautologicalFrame1 K)) = (v K, 1) := rfl


/-- The actual global X₀ section has the two certified dual-frame values on the overlap. -/
theorem coordinate0_overlap :
    (localLeft (line K) (U K 0) (U K 1) (overlapUnit K) (overlap K) inf_le_left
        (restrict (line K) (U K 0) (U K 1) (overlapUnit K) le_top (coordinate0 K)),
      localRight (line K) (U K 0) (U K 1) (overlapUnit K) (overlap K) inf_le_right
        (restrict (line K) (U K 0) (U K 1) (overlapUnit K) le_top (coordinate0 K))) =
      (1, u K) := by
  apply Prod.ext
  · exact coordinate0_first K (overlap K) inf_le_left
  · change res (line K) _ (res (line K) _ (res (line K) _ (coordinateSection K 1 0))) = u K
    simp only [res_res]
    rfl

theorem coordinate1_overlap :
    (localLeft (line K) (U K 0) (U K 1) (overlapUnit K) (overlap K) inf_le_left
        (restrict (line K) (U K 0) (U K 1) (overlapUnit K) le_top (coordinate1 K)),
      localRight (line K) (U K 0) (U K 1) (overlapUnit K) (overlap K) inf_le_right
        (restrict (line K) (U K 0) (U K 1) (overlapUnit K) le_top (coordinate1 K))) =
      (v K, 1) := by
  apply Prod.ext
  · change res (line K) _ (res (line K) _ (res (line K) _ (coordinateSection K 0 1))) = v K
    simp only [res_res]
    rfl
  · exact coordinate1_second K (overlap K) inf_le_right

end WP.Geometry.ProjectiveLineSheaf
